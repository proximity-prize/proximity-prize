import ProximityPrize.SubmissionBinaryLower.PrefixAdjustedBlock6407
set_option Elab.async false

-- merged module PrefixPatchDirections6407
section Merged_PrefixPatchDirections6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open B6407SphericalTensor
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def patchDirection (o : J) (T : Finset J) (sign : ℝ) (j : J) : ℝ :=
  (if j=o then sign else 0)+(if j∈T then 1 else 0)

theorem direction_at (o : J) (T : Finset J) (sign : ℝ) (not : o∉T) :
    patchDirection o T sign o=sign := by simp [patchDirection,not]

theorem direction_mag (o : J) (T : Finset J) (sign : ℝ) (not : o∉T)
    (a : |sign|≤1) (j : J) : |patchDirection o T sign j|≤1 := by
  by_cases h : j=o
  · subst j
    simpa [patchDirection,not] using a
  · by_cases g : j∈T <;> simp [patchDirection,h,g]

theorem direction_dot (o : J) (T : Finset J) (sign : ℝ) (g : J→ℝ) :
    dot g (patchDirection o T sign)=g o*sign+∑ i∈T,g i := by
  unfold dot patchDirection
  simp_rw [mul_add,Finset.sum_add_distrib]
  have a (i : J) : g i*(if i=o then sign else 0)=if i=o then g i*sign else 0 := by
    split_ifs <;> simp_all
  have b (i : J) : g i*(if i∈T then (1:ℝ) else 0)=if i∈T then g i else 0 := by
    split_ifs <;> simp_all
  simp_rw [a,b]
  congr 1
  · rw [Finset.sum_eq_single o]
    · simp
    · intro i _ ne
      simp [ne]
    · simp
  · rw [←Finset.sum_filter]
    simp

theorem direction_norm (o : J) (T : Finset J) (sign : ℝ) (not : o∉T) :
    dot (patchDirection o T sign) (patchDirection o T sign)=sign^2+T.card := by
  rw [direction_dot,direction_at _ _ _ not]
  have h : (∑ i∈T,patchDirection o T sign i)=∑ _i∈T,(1:ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have e : i≠o := fun e => not (e ▸ hi)
    simp [patchDirection,e,hi]
  rw [h]
  simp [pow_two]

theorem direction_trigger (o : J) (T : Finset J) (sign : ℝ) (hit : J→Prop)
    [DecidablePred hit] :
    (∑ i,if hit i then patchDirection o T sign i else 0)=
      (if hit o then sign else 0)+(T.filter hit).card := by
  have e (i : J) : (if hit i then patchDirection o T sign i else 0)=
      (if i=o ∧ hit i then sign else 0)+(if i∈T ∧ hit i then (1:ℝ) else 0) := by
    by_cases w : i=o
    · subst i
      by_cases h : hit o <;> simp [patchDirection,h]
    · by_cases h : hit i <;> simp [patchDirection,w,h]
  simp_rw [e,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single o]
    · simp
    · intro j _ ne
      simp [ne]
    · simp
  · rw [←Finset.sum_filter]
    have q : Finset.univ.filter (fun j => j∈T ∧ hit j)=T.filter hit := by
      ext x
      simp
    rw [q]
    simp

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixPatchDirections6407

-- merged module PrefixSpecialBlocks6407
section Merged_PrefixSpecialBlocks6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark
open B6407Prefix B6407SphericalTensor
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field

variable {L : Type} [Field L] [CharP L 2]

private theorem tangent_gain_math (upper : Bool) (s r : ℝ)
    (spos : 0≤s) (sHi : s≤(if upper then 9 else 5))
    (rp : 0<r) (rHi : r≤(if upper then 6 else 4)) :
    t^2*(if upper then 8 else 4)≤
      (0-(-(p-(if upper then 0 else 2*t))+t*s))^2/r := by
  cases upper
  · have h := tangent_three_compensation s r ⟨spos,sHi⟩ ⟨rp,rHi⟩
    norm_num only [Bool.false_eq_true,if_false]
    convert h using 1 <;> ring
  · have h := tangent_five_compensation s r ⟨spos,sHi⟩ ⟨rp,rHi⟩
    norm_num only [if_true]
    convert h using 1 <;> ring

private theorem tangent_step_math (upper : Bool) (s r : ℝ)
    (spos : 0≤s) (sHi : s≤(if upper then 9 else 5))
    (rlo : 2≤r) (rHi : r≤(if upper then 6 else 4)) :
    let c := p-(if upper then 0 else 2*t)
    let δ := (0-(-c+t*s))/r
    |δ|≤1 ∧ 0<c+δ*(-1) ∧
      t^2*(if upper then 8 else 4)≤(0-(-c+t*s))^2/r := by
  intro c delta
  have cc : 0<c ∧ c≤1 := by
    dsimp [c]
    cases upper <;> norm_num [p,t]
  have tp : 0≤t := by norm_num [t]
  have numerator : 0≤(0:ℝ)-(-c+t*s) := by
    dsimp [c]
    cases upper
    · norm_num [p,t] at sHi ⊢
      linarith only [sHi]
    · norm_num [p,t] at sHi ⊢
      linarith only [sHi]
  have mx : (0:ℝ)-(-c+t*s)≤c := by linarith only [mul_nonneg tp spos]
  have rp : 0<r := by linarith
  have dr0 : 0≤delta := div_nonneg numerator rp.le
  have dr1 : delta≤c/2 := by
    apply (div_le_div_iff₀ rp (by norm_num)).mpr
    exact (mul_le_mul_of_nonneg_right mx (by norm_num)).trans
      (mul_le_mul_of_nonneg_left rlo cc.1.le)
  refine ⟨?_,by linarith only [dr1,cc.1],tangent_gain_math upper s r spos sHi rp rHi⟩
  rw [abs_of_nonneg dr0]
  linarith only [dr1,cc.2]

theorem tangent_center_block (S : Finset (K[X])) (sec : K[X] → L[X]) (upper : Bool)
    (cost : ℕ) (evalOrd fit : K[X] → ℕ)
    (keys : Finset (List L)) (origin : keys) (w : keys→ℕ)
    (tag : Finset keys) (no : origin∉tag)
    (cardLo : 1≤tag.card) (cardHi : tag.card≤(if upper then 5 else 3))
    (mass : (∑ i∈tag,w i)≤(if upper then 9 else 5))
    (origW : w origin=(if upper then 3 else 1)) (wcap : ∀ i,w i≤6)
    (positive : ∀ i : keys,0 < i.val.length)
    (weightRule : ∀ P∈S,(∑ i : keys,if keyMatches i.val (sec P) then w i else 0)=evalOrd P)
    (fitRule : ∀ P∈S,(if keyMatches origin.val (sec P) then (1:ℝ) else 0)=fit P)
    (tags : ∀ P∈S,(tag.filter fun i => keyMatches i.val (sec P)).card=fit P)
    (energy : (∑ i∈Finset.univ.erase origin,(w i)^2)+(if upper then 11 else 1)
      ≤cost+(if upper then 8 else 4))
    (dimension : keys.card+(if upper then 11 else 1)≤cost+1) :
    ∃ blk : CenterBlock S sec (some (if upper then 2 else 1)) cost evalOrd fit,
      ∃ same : blk.keys=keys,0<blk.center (same.symm ▸ origin) := by
  classical
  let j : Fin 4 := if upper then 2 else 1
  let loss : ℕ := if upper then 8 else 4
  let center := baseCenter w (some origin)
  let a := patchDirection origin tag (-1)
  have origWt : w origin=orderWeight j := by cases upper <;> simpa [j,orderWeight] using origW
  have bo : center origin=p-(if upper then 0 else 2*t) := by
    cases upper <;> simp [center,baseCenter,origW] <;> ring
  have B : 0<center origin ∧ center origin≤1 := by rw [bo]; cases upper <;> norm_num [p,t]
  have summ : (∑ i∈tag,center i)=t*(∑ i∈tag,(w i:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have d : origin≠i := fun e => no (e.symm ▸ hi)
    simp [center,baseCenter,d]
  have dotA : dot center a=-(center origin)+t*(∑ i∈tag,(w i:ℝ)) := by
    rw [direction_dot,summ]
    ring
  have dn : dot a a=1+tag.card := by rw [direction_norm _ _ _ no]; norm_num
  have dn2 : (2:ℝ)≤dot a a := by rw [dn]; exact_mod_cast (show 2≤1+tag.card by omega)
  have dnPos : 0<dot a a := by linarith
  have sm : 0≤∑ i∈tag,(w i:ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have m : (∑ i∈tag,(w i:ℝ))≤(if upper then 9 else 5) := by
    cases upper <;> exact_mod_cast mass
  have r : (1:ℝ)+tag.card≤(if upper then 6 else 4) := by
    cases upper
    · have n : tag.card≤3 := cardHi
      exact_mod_cast (show 1+tag.card≤4 by omega)
    · have n : tag.card≤5 := cardHi
      exact_mod_cast (show 1+tag.card≤6 by omega)
  have joined := tangent_step_math upper (∑ i∈tag,(w i:ℝ)) (1+tag.card) sm m (dn ▸ dn2) r
  dsimp only at joined
  have step : |(0-dot center a)/dot a a|≤1 := by
    rw [dotA,bo,dn]
    exact joined.1
  have originPos : 0<center origin+((0-dot center a)/dot a a)*a origin := by
    have d : a origin=(-1:ℝ) := direction_at origin tag _ no
    rw [d,dotA,bo,dn]
    exact joined.2.1
  have obs (P : K[X]) (hP : P∈S) :
      (∑ i : keys,if keyMatches i.val (sec P) then a i else 0)=0 := by
    rw [direction_trigger,tags P hP,←fitRule P hP]
    by_cases h : keyMatches origin.val (sec P) <;> simp [h]
  have gain (b : Bool) : t^2*loss+multiplier b*(0:ℕ)≤(0-dot center a)^2/dot a a := by
    rw [dotA,bo,dn]
    have cast_loss : (loss:ℝ)=(if upper then 8 else 4) := by cases upper <;> norm_num [loss]
    rw [cast_loss,Nat.cast_zero,mul_zero,add_zero]
    exact joined.2.2
  have changeE : (∑ i∈Finset.univ.erase origin,(w i)^2)+orderDebit j≤cost+loss := by
    cases upper <;> simpa [j,loss,orderDebit] using energy
  have dim : keys.card+orderDebit j≤cost+1+0 := by
    cases upper <;> simpa [j,orderDebit] using dimension
  exact adjusted_origin_block S sec j (by cases upper <;> decide) cost evalOrd fit keys origin w
    origWt wcap positive weightRule fitRule a 0
    (direction_mag _ _ _ no (by norm_num)) obs dnPos step originPos loss 0 changeE dim
    (by omega) gain

theorem wrong_center_block (S : Finset (K[X])) (sec : K[X] → L[X])
    (cost : ℕ) (evalOrd fit : K[X] → ℕ)
    (keys : Finset (List L)) (origin : keys) (w : keys→ℕ)
    (tag : Finset keys) (no : origin∉tag)
    (cardHi : tag.card≤2) (mass : (∑ i∈tag,w i)≤2)
    (origW : w origin=3) (wcap : ∀ i,w i≤6)
    (positive : ∀ i : keys,0 < i.val.length)
    (weightRule : ∀ P∈S,(∑ i : keys,if keyMatches i.val (sec P) then w i else 0)=evalOrd P)
    (fitRule : ∀ P∈S,(if keyMatches origin.val (sec P) then (1:ℝ) else 0)=fit P)
    (tags : ∀ P∈S,(tag.filter fun i => keyMatches i.val (sec P)).card+fit P=1)
    (energy : (∑ i∈Finset.univ.erase origin,(w i)^2)+11≤cost+2)
    (dimension : keys.card+11≤cost+3) :
    ∃ blk : CenterBlock S sec (some 2) cost evalOrd fit,
      ∃ same : blk.keys=keys,0<blk.center (same.symm ▸ origin) := by
  classical
  let center := baseCenter w (some origin)
  let a := patchDirection origin tag 1
  have bo : center origin=p := by simp [center,baseCenter,origW] <;> ring
  have summ : (∑ i∈tag,center i)=t*(∑ i∈tag,(w i:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have d : origin≠i := fun e => no (e.symm ▸ hi)
    simp [center,baseCenter,d]
  have dotA : dot center a=p+t*(∑ i∈tag,(w i:ℝ)) := by
    rw [direction_dot,summ,bo,mul_one]
  have dn : dot a a=1+tag.card := by rw [direction_norm _ _ _ no]; norm_num
  have dn1 : (1:ℝ)≤dot a a := by rw [dn]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have dnPos : 0<dot a a := by linarith
  have sm : 0≤∑ i∈tag,(w i:ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have sm2 : (∑ i∈tag,(w i:ℝ))≤2 := by exact_mod_cast mass
  have num : 0≤1-dot center a := by rw [dotA]; norm_num [p,t] <;> linarith only [sm2]
  have dep : 0≤(1-dot center a)/dot a a := div_nonneg num dnPos.le
  have orig : 0<center origin+((1-dot center a)/dot a a)*a origin := by
    have d : a origin=1 := direction_at origin tag _ no
    rw [d,bo,mul_one]
    have tp : 0<p := by norm_num [p]
    linarith only [tp,dep]
  have step : |(1-dot center a)/dot a a|≤1 := by
    rw [abs_of_nonneg dep]
    apply (div_le_iff₀ dnPos).mpr
    rw [one_mul,dotA]
    have zp : 0≤p+t*(∑ i∈tag,(w i:ℝ)) := add_nonneg (by norm_num [p])
      (mul_nonneg (by norm_num [t]) sm)
    linarith only [zp,dn1]
  have obs (P : K[X]) (hP : P∈S) :
      (∑ i : keys,if keyMatches i.val (sec P) then a i else 0)=1 := by
    rw [direction_trigger,fitRule P hP]
    have h : ((tag.filter fun i => keyMatches i.val (sec P)).card:ℝ)+fit P=1 := by exact_mod_cast tags P hP
    linarith only [h]
  have gain (b : Bool) : t^2*(2:ℕ)+multiplier b*(2:ℕ)≤(1-dot center a)^2/dot a a := by
    rw [dotA,dn]
    have r : (1:ℝ)+tag.card≤3 := by exact_mod_cast (show 1+tag.card≤3 by omega)
    have code := wrong_ordinate_compensation _ _ b ⟨sm,sm2⟩ ⟨by positivity,r⟩
    convert code using 1 <;> ring
  exact adjusted_origin_block S sec 2 (by decide) cost evalOrd fit keys origin w
    (by simpa [orderWeight] using origW) wcap positive weightRule fitRule a 1
    (direction_mag _ _ _ no (by norm_num)) obs dnPos step orig 2 2
    (by simpa [orderDebit] using energy) (by simpa [orderDebit,add_assoc] using dimension)
    (by omega) gain

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixSpecialBlocks6407
