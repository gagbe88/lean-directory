import SplStakePoolCore

open Aeneas Aeneas.Std Aeneas.Std.WP Result

private theorem mod128_eq (x : Std.U64) :
    x.val % 2 ^ UScalarTy.U128.numBits = x.val := by
  apply Nat.mod_eq_of_lt
  have hb := x.bv.isLt
  show x.bv.toNat < 2 ^ (128 : Nat)
  exact lt_trans hb (by norm_num)

/-- `u64::try_from` on a `u128`: on success the value is unchanged. -/
private theorem try_from_u128_u64_spec (i : Std.U128) :
    U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from i
      ⦃ r => match r with
        | .Ok x => x.val = i.val
        | .Err _ => True ⦄ := by
  unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
    core.num.tryFromUScalar
  split <;> simp only [WP.spec_ok]
  · have hcast := UScalar.cast_inBounds_spec (src_ty := .U128) (tgt_ty := .U64) i
      (by omega)
    simp only [lift, WP.spec_ok] at hcast
    exact hcast

/-- Deposit: the minted tokens satisfy `tokens * total ≤ lamports * supply`. -/
private theorem deposit_key
    (pool : spl_stake_pool_core.state.StakePool) (lamports : Std.U64)
    (hempty : pool.pool_token_supply.val = 0 → pool.total_lamports.val = 0) :
    spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit pool lamports
      ⦃ r => ∀ t, r = some t →
          t.val * pool.total_lamports.val ≤
            lamports.val * pool.pool_token_supply.val ⦄ := by
  unfold spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit
  split
  · simp only [WP.spec_ok]
    intro t ht
    injection ht with ht
    subst ht
    simp_all [UScalar.eq_equiv]
  · split
    · simp only [WP.spec_ok]
      intro t ht
      injection ht with ht
      subst ht
      simp_all [UScalar.eq_equiv]
    · step*
      cases o with
      | none =>
        simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
      | some val =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
        step*
        cases o1 with
        | none => simp_all
        | some val1 =>
          step*
          step with try_from_u128_u64_spec
          cases r with
          | Ok x =>
            simp only [core.result.Result.ok, WP.spec_ok]
            intro t ht
            injection ht with ht
            subst ht
            subst i_post; subst i1_post; subst i2_post
            simp only [UScalar.cast_val_eq] at o_post o1_post
            obtain ⟨-, hval, -⟩ := o_post
            obtain ⟨-, hval1, -⟩ := o1_post
            rw [r_post, hval1, hval]
            have hdiv := Nat.div_mul_le_self
              (lamports.val % 2 ^ UScalarTy.U128.numBits *
                (pool.pool_token_supply.val % 2 ^ UScalarTy.U128.numBits))
              (pool.total_lamports.val % 2 ^ UScalarTy.U128.numBits)
            have hm1 := Nat.mod_le lamports.val (2 ^ UScalarTy.U128.numBits)
            have hm2 := Nat.mod_le pool.pool_token_supply.val
              (2 ^ UScalarTy.U128.numBits)
            have hm3 : pool.total_lamports.val % 2 ^ UScalarTy.U128.numBits =
                pool.total_lamports.val := mod128_eq _
            rw [hm3] at hdiv ⊢
            have hmul := Nat.mul_le_mul hm1 hm2
            omega
          | Err e =>
            simp [core.result.Result.ok]

/-- Withdraw: the lamports paid out are exactly
`⌊tokens * total / supply⌋` in natural-number division. -/
private theorem withdraw_eq
    (pool : spl_stake_pool_core.state.StakePool) (tokens : Std.U64) :
    spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount pool tokens
      ⦃ r => ∀ o, r = some o →
          o.val = tokens.val * pool.total_lamports.val /
            pool.pool_token_supply.val ⦄ := by
  unfold spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount
  step*
  cases o with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some val =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    step
    split
    · rename_i hlt
      simp only [WP.spec_ok]
      intro o ho
      injection ho with ho
      subst ho
      subst i_post; subst i1_post; subst cf_post
      simp only [UScalar.cast_val_eq] at o_post
      obtain ⟨-, hval, -⟩ := o_post
      rw [mod128_eq, mod128_eq] at hval
      have hlt : val.val < pool.pool_token_supply.val := by
        have h := hlt
        simp only [UScalar.lt_equiv, UScalar.cast_val_eq, mod128_eq] at h
        exact h
      have hlt' : tokens.val * pool.total_lamports.val <
          pool.pool_token_supply.val := by
        rw [← hval]; exact hlt
      simp [Nat.div_eq_of_lt hlt']
    · split
      · rename_i hge hzero
        simp only [WP.spec_ok]
        intro o ho
        injection ho with ho
        subst ho
        subst cf_post
        have hzero : pool.pool_token_supply.val = 0 := by
          have h := hzero
          simp only [UScalar.eq_equiv, UScalar.cast_val_eq, mod128_eq] at h
          exact h
        simp [hzero]
      · step*
        cases o1 with
        | none => simp_all
        | some val1 =>
          step*
          step with try_from_u128_u64_spec
          cases r with
          | Ok x =>
            simp only [core.result.Result.ok, WP.spec_ok]
            intro o ho
            injection ho with ho
            subst ho
            subst i_post; subst i1_post; subst cf_post
            simp only [UScalar.cast_val_eq] at o_post o1_post
            obtain ⟨-, hval, -⟩ := o_post
            obtain ⟨-, hval1, -⟩ := o1_post
            rw [mod128_eq, mod128_eq] at hval
            rw [mod128_eq, hval] at hval1
            rw [r_post, hval1]
          | Err e =>
            simp [core.result.Result.ok]

theorem spl_stake_pool_core.state.StakePool.deposit_then_withdraw_no_profit
    (pool pool' : spl_stake_pool_core.state.StakePool) (lamports tokens out : Aeneas.Std.U64)
    (hempty : pool.pool_token_supply.val = 0 → pool.total_lamports.val = 0)
    (hdeposit : spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit pool lamports =
      Aeneas.Std.Result.ok (some tokens))
    (hlamports : pool'.total_lamports.val = pool.total_lamports.val + lamports.val)
    (hsupply : pool'.pool_token_supply.val = pool.pool_token_supply.val + tokens.val)
    (hwithdraw : spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount pool' tokens =
      Aeneas.Std.Result.ok (some out)) :
    out.val ≤ lamports.val := by
  have hkey := deposit_key pool lamports hempty
  rw [hdeposit] at hkey
  simp only [WP.spec_ok] at hkey
  have hkey' := hkey tokens rfl
  have hout := withdraw_eq pool' tokens
  rw [hwithdraw] at hout
  simp only [WP.spec_ok] at hout
  have hout' := hout out rfl
  rw [hlamports, hsupply] at hout'
  rw [hout']
  apply Nat.div_le_of_le_mul
  nlinarith [hkey']
