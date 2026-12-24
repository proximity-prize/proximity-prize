-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary038

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- SoundingsOrbit71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset Soundings71
open ProximityPrize.Benchmark Koala73.Protocol Screen
open scoped Classical _root_.Differential
local notation "Y₀" => (MvPolynomial.X 0 : Raw)
local notation "Y₁" => (MvPolynomial.X 1 : Raw)
local notation "Y₂" => (MvPolynomial.X 2 : Raw)
def vel (A H : Raw) : Fin 3 → Raw := ![A*Y₁,A*(2*Y₂),3*H]
def fieldRule (A H : Raw) := rule A (vel A H)
def const : K →+* Rat := ιR.comp (C.comp Polynomial.C)
def time : Rat := ιR (C Polynomial.X)
variable {A H π : Raw}
theorem written (A H : Raw) (p : Raw) :
    drive A (vel A H) p = A*(dotC p+pderiv 0 p*Y₁+pderiv 1 p*(2*Y₂)) + pderiv 2 p*(3*H) := by
  simp only [drive,Fin.sum_univ_succ,Fin.sum_univ_zero]
  simp [vel]
  ring
theorem natural_unit (hπ : Prime π) (k : ℤ) (hk : (k : Rat) ≠ 0) : ¬π ∣ (k:Raw) := by
  have hn : (k : K) ≠ 0 := by
    intro he
    apply hk
    simpa using congrArg const he
  have he : IsUnit (k:Raw) := by
    simpa using (isUnit_iff_ne_zero.mpr hn).map (C.comp Polynomial.C : K →+* Raw)
  exact fun h => hπ.not_isUnit (isUnit_of_dvd_unit h he)
theorem active (hp : Prime π) (hA : π ∣ A) (hH : ¬π ∣ H) (hD : ¬π ∣ pderiv 2 A) :
    ¬π ∣ drive A (vel A H) A := by
  have hn : (3:K) ≠ 0 := by
    exact_mod_cast (show ((3:ℕ) : K) ≠ 0 from fun he =>
      Nat.not_dvd_of_pos_of_lt (by decide) (by decide : 3 < 2130706433)
        ((CharP.cast_eq_zero_iff _ 2130706433 _).mp he))
  have h3 : ¬π ∣ (3:Raw) := by
    have hu : IsUnit (3:Raw) := by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hn).map (C.comp Polynomial.C : K →+* Raw)
    exact fun h => hp.not_isUnit (isUnit_of_dvd_unit h hu)
  rw [written,dvd_add_right (dvd_mul_of_dvd_left hA _)]
  exact fun h => (hp.dvd_or_dvd h).elim hD (fun hh => (hp.dvd_or_dvd hh).elim h3 hH)
structure Mixed (A H π : Raw) : Prop where
  ne : A ≠ 0
  prime : Prime π
  factor : π ∣ A
  free : ¬π ∣ H
  slope : ¬π ∣ pderiv 2 A
namespace Mixed
variable (M : Mixed A H π)
theorem deriv_apply (p : Raw) : (fieldRule A H).act (ιR p) = ιR (drive A (vel A H) p) / ιR A :=
  (fieldRule A H).formula p
include M in
theorem regular (p : Raw) :
    ιR (drive A (vel A H) p) = ιR A * (fieldRule A H).act (ιR p) := by
  rw [deriv_apply,mul_div_cancel₀ _ ((map_ne_zero_iff _ inj).mpr M.ne)]
def branch (M : Mixed A H π) : @Branch Raw Rat _ _ _ (fieldRule A H).differential := by
  letI := (fieldRule A H).differential
  exact {
    ρ := ιR
    inj := inj
    frac := by
      intro z
      obtain ⟨a,b,hb,ha⟩ := quot z
      exact ⟨a,b,(map_ne_zero_iff _ inj).mp hb,((div_eq_iff hb).mpr ha).symm⟩
    π := π
    prime := M.prime
    ints := natural_unit M.prime
    A := A
    ne := M.ne
    factor := M.factor
    regular := fun p => ⟨_,M.regular p⟩
    moving := ⟨_,active M.prime M.factor M.free M.slope,M.regular _⟩
    }
end Mixed
end Koala73.Slices.Orbit.Soundings
end
end

/- SoundingsClock71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset Soundings71
open ProximityPrize.Benchmark Koala73.Protocol Screen
open scoped Classical _root_.Differential
def states (A H : Raw) : Fin 4 → Rat :=
  ![ιR (MvPolynomial.X 0),ιR (MvPolynomial.X 1),ιR (MvPolynomial.X 2),ιR H / ιR A]
variable {A H π : Raw}
namespace Mixed
variable (M : Mixed A H π)
local notation "D₁" => Rule.act (fieldRule A H)
include M
theorem base_ne : ιR A ≠ 0 := (map_ne_zero_iff _ inj).mpr M.ne
theorem coefficient (c : Polynomial K) :
    D₁ (ιR (C c)) = ιR (C (Polynomial.derivative c)) := by
  rw [deriv_apply,drive_C,map_mul,mul_div_cancel_right₀ _ M.base_ne]
theorem fixed (c : K) : D₁ (const c) = 0 := by
  change D₁ (ιR (C (Polynomial.C c))) = 0
  rw [M.coefficient,Polynomial.derivative_C,map_zero,map_zero]
theorem tick : D₁ time = 1 := by
  rw [time,M.coefficient,Polynomial.derivative_X,map_one,map_one]
theorem slot (i : Fin 3) : D₁ (ιR (MvPolynomial.X i)) =
    (i.val+1:Rat)*states A H i.succ := by
  rw [deriv_apply,drive_var]
  have hn := M.base_ne
  fin_cases i
  · change ιR (A * MvPolynomial.X 1) / ιR A =
      ((↑(0:ℕ) : Rat) + 1) * ιR (MvPolynomial.X 1)
    rw [map_mul,mul_div_cancel_left₀ _ hn,Nat.cast_zero,zero_add,one_mul]
  · change ιR (A * (2 * MvPolynomial.X 2)) / ιR A =
      ((↑(1:ℕ) : Rat) + 1) * ιR (MvPolynomial.X 2)
    rw [map_mul,mul_div_cancel_left₀ _ hn,map_mul,map_ofNat,Nat.cast_one,one_add_one_eq_two]
  · change ιR (3 * H) / ιR A =
      ((↑(2:ℕ) : Rat) + 1) * (ιR H / ιR A)
    rw [map_mul,map_ofNat,mul_div_assoc]
    norm_num only
theorem tower : D₁ (D₁ (D₁ (states A H 0))) = 6*(ιR H / ιR A) := by
  have h₀ : D₁ (states A H 0) = states A H 1 := by
    change D₁ (ιR (MvPolynomial.X 0)) = states A H ((0:Fin 3).succ)
    simpa only [Fin.val_zero,Nat.cast_zero,zero_add,one_mul] using M.slot 0
  have h₁ : D₁ (states A H 1) = 2*states A H 2 := by
    change D₁ (ιR (MvPolynomial.X 1)) = _
    rw [M.slot]
    norm_num
  have h₂ : D₁ (states A H 2) = 3*(ιR H / ιR A) := by
    change D₁ (ιR (MvPolynomial.X 2)) = _
    rw [M.slot]
    norm_num [states]
  rw [h₀,h₁,show (2:Rat)*states A H 2 = states A H 2 + states A H 2 by ring,
    Rule.add,h₂]
  ring
theorem has_pole : letI := (fieldRule A H).differential
    M.branch.unit (ιR A * D₁ (D₁ (D₁ (states A H 0)))) := by
  have hs : (6:K) ≠ 0 := by
    exact_mod_cast (show ((6:ℕ) : K) ≠ 0 from fun he =>
      Nat.not_dvd_of_pos_of_lt (by decide) (by decide : 6 < 2130706433)
        ((CharP.cast_eq_zero_iff _ 2130706433 _).mp he))
  have h6 : ¬π ∣ (6:Raw) := by
    have hu : IsUnit (6:Raw) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hs).map (C.comp Polynomial.C : K →+* Raw)
    exact fun h => M.prime.not_isUnit (isUnit_of_dvd_unit h hu)
  rw [M.tower,mul_left_comm,mul_div_cancel₀ _ M.base_ne]
  letI := (fieldRule A H).differential
  change M.branch.unit (6*ιR H)
  have h₁ : M.branch.unit (6:Rat) := by
    rw [←map_ofNat M.branch.ρ 6]
    exact M.branch.regular_unit h6
  exact M.branch.mul h₁ (M.branch.regular_unit M.free)
end Mixed
end Koala73.Slices.Orbit.Soundings
end
end

/- SoundingsChain71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset Soundings71
open ProximityPrize.Benchmark Koala73.Protocol Screen
open scoped Classical _root_.Differential
variable {F : Type*} [Field F] [_root_.Differential F] {φ : Four →+* F}
def respects (φ : Four →+* F) : Prop :=
  ∀ c, (φ (C c))′ = φ (C (Polynomial.derivative c))
theorem chain (hc : respects φ) (p : Four) :
    (φ p)′ = φ (dotC p) + ∑ i : Fin 4, φ (pderiv i p) * (φ (MvPolynomial.X i))′ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [hc c,dotC_C]
  | add p q hp hq =>
    simp only [map_add,dotC_add,hp,hq,add_mul,sum_add_distrib]
    ring
  | mul_X p j hp =>
    rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hp,dotC_mul_X,map_mul]
    have he : ∑ i : Fin 4, φ (pderiv i (MvPolynomial.X j)) * (φ (MvPolynomial.X i))′ =
        (φ (MvPolynomial.X j))′ := by
      rw [sum_eq_single j]
      · simp
      · intro i _ hi
        rw [pderiv_X_of_ne hi.symm,map_zero,zero_mul]
      simp
    have hh : ∑ i : Fin 4, φ (pderiv i (p * MvPolynomial.X j)) * (φ (MvPolynomial.X i))′ =
        φ p * (φ (MvPolynomial.X j))′ + φ (MvPolynomial.X j) *
        ∑ i : Fin 4, φ (pderiv i p) * (φ (MvPolynomial.X i))′ := by
      conv => rhs; lhs; rhs;rw [←he]
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [pderiv_mul,map_add,map_mul,map_mul]
      ring
    rw [hh]
    ring
theorem run_chain (hc : respects φ) (A p : Four) (v : Fin 4 → Four)
    (hv : ∀ j, φ (v j) = φ A * (φ (MvPolynomial.X j))′) :
    φ (drive A v p) = φ A * (φ p)′ := by
  rw [drive,map_add,map_mul,map_sum,chain hc,mul_add,mul_sum,mul_comm _ (φ (dotC p))]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [map_mul,hv]
  ring
abbrev last : Fin 4 := 3
theorem partial_chain (hc : respects φ) (p : Four) (v : Fin 4 → Four)
    (hv : ∀ j, j ≠ last → φ (v j) = (φ (MvPolynomial.X j))′) (hz : v last = 0) :
    (φ p)′ = φ (along v p) + φ (pderiv last p) * (φ (MvPolynomial.X last))′ := by
  rw [chain hc,along,map_add,map_sum]
  have hs : ∑ j, φ (pderiv j p) * (φ (MvPolynomial.X j))′ =
      (∑ j, φ (pderiv j p * v j)) + ∑ j, if j = last then
         φ (pderiv last p) * (φ (MvPolynomial.X last))′ else 0 := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [map_mul]
    split
    next hi => subst i;rw [hz,map_zero,mul_zero,zero_add]
    next hi => rw [hv _ hi,add_zero]
  rw [hs]
  simp [add_assoc]
end Koala73.Slices.Orbit.Soundings
end
end

/- SoundingsPath71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset Soundings71
open ProximityPrize.Benchmark Koala73.Protocol Screen LakeRidge71
open scoped Classical _root_.Differential
variable {F : Type*} [Field F] [_root_.Differential F] {φ : Four →+* F}
variable {w : Fin 4 → ℕ} {n : ℕ} {V : Motion w n K}
abbrev walk : Fin 4 → Four := stride (k:=3) last
structure Shape (V : Motion w n K) (p : Four) : Prop where
  base : V.base = pderiv last p
  drift : V.drift = along walk (pderiv last p)
  vector : V.vector = Motion.topStep last walk p
  bare : pderiv last (pderiv last p) = 0
structure Track (V : Motion w n K) (φ : Four →+* F) : Prop where
  cf : respects φ
  drift : φ V.drift = (φ V.base)′
  vector : ∀ j, φ (V.vector j) = φ V.base * (φ (MvPolynomial.X j))′
theorem track {p : Four} (hv : Shape V p) (hc : respects φ) (he : φ p = 0)
    (hs : ∀ j, j ≠ last → φ (walk j) = (φ (MvPolynomial.X j))′) :
    Track V φ := by
  refine ⟨hc,?_,?_⟩
  · rw [hv.drift,hv.base,partial_chain hc _ walk hs (stride_zero _),hv.bare,map_zero,zero_mul,add_zero]
  intro j
  rw [hv.vector,hv.base,Motion.topStep]
  split
  next hh =>
    subst j
    have hr := partial_chain hc p walk hs (stride_zero _)
    rw [he,map_zero] at hr
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_right hr.symm
  next hh => rw [map_mul,hs _ hh,mul_comm]
open _root_.Differential in
theorem clear_step (a b : F) (j : ℕ) :
    a * (a^j * b)′ - j * a′ * (a^j * b) = a^(j+1) * b′ := by
  rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,smul_eq_mul]
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one,pow_succ _ (j+1),pow_succ _ j]
    ring
theorem follow (ht : Track V φ) (p : Four) (j : ℕ) :
    φ (V.follow p j) = φ V.base ^ j * (_root_.Differential.deriv : F → F)^[j] (φ p) := by
  induction j with
  | zero => simp [Motion.follow]
  | succ j ih =>
    have hr := run_chain ht.cf V.base (V.follow p j) V.vector ht.vector
    rw [Motion.follow,map_sub,map_mul,map_mul,map_natCast,map_natCast,ht.drift]
    rw [show V.run (V.follow p j) = drive V.base V.vector (V.follow p j) from rfl,hr,ih,
      Function.iterate_succ_apply',clear_step]
end Koala73.Slices.Orbit.Soundings
end
end

/- BuckskinPrime71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
namespace Buckskin
variable {A H : Raw} {f : Four} {r : I → K} {g : Decoders} {t u : Finset K} {a : ℕ}
theorem active_prime (ha : pderiv 2 A ≠ 0) :
    ∃ π : Raw, Prime π ∧ π ∣ A ∧ pderiv 2 π ≠ 0 := by
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (ha (map_zero _)).elim
  | unit x hx =>
    obtain ⟨y,hy⟩ := hx.exists_right_inv
    have hn : x * y ≠ 0 := hy ▸ one_ne_zero
    have hh := congrArg totalDegree hy
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      totalDegree_one] at hh
    apply (ha _).elim
    rw [totalDegree_eq_zero_iff_eq_C.mp (show x.totalDegree = 0 by omega), pderiv_C]
  | mul x i _ hi ih =>
    by_cases hv : pderiv 2 i = 0
    · have hx : pderiv 2 x ≠ 0 := by
        intro hx'
        apply ha
        rw [pderiv_mul, hv, hx', zero_mul, mul_zero, zero_add]
      obtain ⟨π,hπ,hx',hne⟩ := ih hx
      exact ⟨π,hπ,dvd_mul_of_dvd_right hx' _,hne⟩
    exact ⟨i,hi.prime,dvd_mul_right _ _,hv⟩
theorem split_weight {m n : ℕ} {P Q : MvPolynomial (Fin m) (Polynomial K)}
    (hn : P * Q ≠ 0) (hw : WeightCap Fin.val n (P * Q)) :
    ∃ i j : ℕ, i + j ≤ n ∧ WeightCap Fin.val i P ∧ WeightCap Fin.val j Q := by
  have ht := hw.mapped toGeneric
  have hp := (map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr
    (left_ne_zero_of_mul hn)
  have hq := (map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr
    (right_ne_zero_of_mul hn)
  rw [map_mul, ← Loom.cap_equiv, Loom.weight_mul _ hp hq] at ht
  refine ⟨_,_,ht,(Loom.highest _ _).via ?_,(Loom.highest _ _).via ?_⟩
  · rw [support_map_of_injective _ injGeneric]
  · rw [support_map_of_injective _ injGeneric]
theorem active_weight {i : ℕ} (ha : pderiv 2 A ≠ 0)
    (hw : WeightCap Fin.val i A) : 2 ≤ i := by
  obtain ⟨e,he⟩ := support_nonempty.mpr ha
  have hx : e + Finsupp.single 2 1 ∈ A.support := by
    rw [mem_support_iff]
    exact left_ne_zero_of_mul (by rw [←coeff_pderiv];exact mem_support_iff.mp he)
  have hb := hw _ hx
  rw [map_add,Finsupp.weight_single,one_smul] at hb
  exact (Nat.le_add_left 2 _).trans hb
theorem simple (ha : pderiv 2 A ≠ 0) (hw : WeightCap Fin.val 2 A)
    {π : Raw} (hv : pderiv 2 π ≠ 0) : ¬ π ∣ pderiv 2 A := by
  rintro ⟨q,hq⟩
  have ht : WeightCap Fin.val 0 (pderiv 2 A) := hw.pd 2
  rw [hq] at ha ht
  obtain ⟨i,j,hij,hi,_⟩ := split_weight ha ht
  have hh := active_weight hv hi
  omega
theorem shrink_raise (A : Raw) : LakeCove71.shrink (rename Fin.castSucc A) = A := by
  rw [LakeCove71.shrink,rename_rename]
  have hh : LakeCove71.drop ∘ (Fin.castSucc : Fin 3 → Fin 4) = id := by
    funext i
    fin_cases i <;> rfl
  rw [hh,rename_id]
  rfl
theorem no_common (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 34531829982375001 ≤ u.card)
    (ht : f.totalDegree ≤ 14) (hw : WeightCap Fin.val 5 f) (hf : f ≠ 0)
    (he : f = MvPolynomial.X 3 * rename Fin.castSucc A + rename Fin.castSucc H)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0)
    (hu : ∀ z ∈ u, eval (LakeRidge71.jet g z) (rename Fin.castSucc A) ≠ 0)
    {π : Raw} (hπ : π ∣ A) (hp : pderiv 2 π ≠ 0) : ¬ π ∣ H := by
  rintro ⟨y,hy⟩
  obtain ⟨x,hx⟩ := hπ
  let q : Four := MvPolynomial.X 3 * rename Fin.castSucc x + rename Fin.castSucc y
  have hq : f = rename Fin.castSucc π * q := by
    rw [he,hx,hy,map_mul,map_mul]
    unfold q
    ring
  rw [hq] at ht hw hf
  have hne := right_ne_zero_of_mul hf
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hf) hne] at ht
  obtain ⟨i,j,hij,hi,hj⟩ := split_weight hf hw
  have hπw := LakeCove71.shrink_weight hi
  rw [shrink_raise] at hπw
  have hi' := active_weight hp hπw
  apply hne
  apply LakeCove71.restA_limit hg hd hs hl (by omega) (hj.mono (by omega))
  intro z hz
  have hπz : eval (LakeRidge71.jet g z) (rename Fin.castSucc π) ≠ 0 := by
    intro hz'
    apply hu z hz
    rw [hx,map_mul,map_mul,hz',zero_mul]
  have hzero := hv z hz
  rw [hq,map_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hπz
theorem prime_from_data (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 34531829982375001 ≤ u.card)
    (ht : f.totalDegree ≤ 14) (hw : WeightCap Fin.val 5 f) (hf : f ≠ 0)
    (he : f = MvPolynomial.X 3 * rename Fin.castSucc A + rename Fin.castSucc H)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0)
    (hu : ∀ z ∈ u, eval (LakeRidge71.jet g z) (rename Fin.castSucc A) ≠ 0)
    (ha : pderiv 2 A ≠ 0) (hw' : WeightCap Fin.val 2 A) :
    ∃ π : Raw, Prime π ∧ π ∣ A ∧ ¬ π ∣ H * pderiv 2 A := by
  obtain ⟨π,hπ,hp,hv'⟩ := active_prime ha
  refine ⟨π,hπ,hp,?_⟩
  intro hh
  exact (hπ.dvd_or_dvd hh).elim
    (no_common hg hd hs hl ht hw hf he hv hu hp hv') (simple ha hw' hv')
theorem prime_retained (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 34531829982375001 ≤ u.card)
    (ht : f.totalDegree ≤ 14) (hw : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0)
    (hu : ∀ z ∈ u, eval (LakeRidge71.jet g z) (pderiv 3 f) ≠ 0)
    (ha : pderiv 2 (LakeCove71.shrink (pderiv 3 f)) ≠ 0) :
    ∃ π : Raw, Prime π ∧ π ∣ LakeCove71.shrink (pderiv 3 f) ∧
      ¬ π ∣ LakeCove71.shrink (LakeCove71.remainder f) *
        pderiv 2 (LakeCove71.shrink (pderiv 3 f)) := by
  open LakeCove71 in
    have hp : (pderiv 3 f).totalDegree ≤ 13 := total ((WeightCap.of_total ht).pd 3)
    have hw' : WeightCap Fin.val 2 (pderiv 3 f) := hw.pd 3
    have hn : (3 : Fin 4) ∉ (pderiv 3 f).vars :=
      low_index (hp.trans_lt (by decide)) hw' (by decide)
    have hr : (3 : Fin 4) ∉ (remainder f).vars := by
      have hd' : (remainder f).totalDegree ≤ 14 :=
        total ((WeightCap.of_total ht).sub ((WeightCap.var _).mul (WeightCap.of_total hp)))
      apply absent (hd'.trans_lt (by decide))
      rw [remainder,map_sub,pderiv_mul,pderiv_X_self,pderiv_eq_zero_of_notMem_vars hn]
      ring
    have hf : f ≠ 0 := by
      intro he
      apply ha
      rw [he,map_zero,map_zero,map_zero]
    refine prime_from_data hg hd hs hl ht hw hf ?_ hv ?_ ha (shrink_weight hw')
    · rw [unshrink hn,unshrink hr,remainder]
      ring
    rw [unshrink hn]
    exact hu
theorem mixed_retained (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 34531829982375001 ≤ u.card)
    (ht : f.totalDegree ≤ 14) (hw : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0)
    (hu : ∀ z ∈ u, eval (LakeRidge71.jet g z) (pderiv 3 f) ≠ 0)
    (ha : pderiv 2 (LakeCove71.shrink (pderiv 3 f)) ≠ 0) :
    ∃ π : Raw, Mixed (LakeCove71.shrink (pderiv 3 f))
      (-LakeCove71.shrink (LakeCove71.remainder f)) π := by
  obtain ⟨π,hπ,hp,hv'⟩ := prime_retained hg hd hs hl ht hw hv hu ha
  refine ⟨π,?_,hπ,hp,?_,?_⟩
  · intro h
    exact ha (by rw [h,map_zero])
  · intro h
    exact hv' (dvd_mul_of_dvd_left (dvd_neg.mp h) _)
  · intro h
    exact hv' (dvd_mul_of_dvd_right h _)
theorem mixed (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 34603829982375000 ≤ u.card)
    (ht : f.totalDegree ≤ 14) (hw : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0)
    (ha : pderiv 2 (LakeCove71.shrink (pderiv 3 f)) ≠ 0) :
    ∃ π : Raw, Mixed (LakeCove71.shrink (pderiv 3 f))
      (-LakeCove71.shrink (LakeCove71.remainder f)) π := by
  let v := u.filter fun z => eval (LakeRidge71.jet g z) (pderiv 3 f) = 0
  have hs' : v ⊆ u := filter_subset _ _
  have hc : v.card < 72000000000000 := by
    by_contra! hn
    have hp : (pderiv 3 f).totalDegree ≤ 13 :=
      LakeCove71.total ((WeightCap.of_total ht).pd 3)
    have hw' : WeightCap Fin.val 2 (pderiv 3 f) := hw.pd 3
    have hx := LakeCove71.low_index (hp.trans_lt (by decide)) hw'
      (show 2 < (3 : Fin 4).val by decide)
    have hzero : LakeCove71.shrink (pderiv 3 f) = 0 := by
      apply LakeRidge71.sparseOn hg (hs'.trans hs) hd (LakeRidge71.edge_room hn)
        (by decide) (LakeRidge71.weight_limit_at (LakeCove71.shrink_degree hp)
          (LakeCove71.shrink_weight hw') (by decide))
      intro z hz
      exact (LakeCove71.shrink_eval hx g z).trans (mem_filter.mp hz).2
    apply ha
    rw [hzero,map_zero]
  apply mixed_retained hg hd (show u \ v ⊆ t from sdiff_subset.trans hs) _ ht hw
    (fun z hz => hv z (mem_sdiff.mp hz).1) _ ha
  · rw [card_sdiff_of_subset hs']
    omega
  intro z hz he
  exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)
theorem mixed_partial (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 34603829982375000 ≤ u.card)
    (ht : f.totalDegree ≤ 14) (hw : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0)
    (ha : pderiv 2 (pderiv 3 f) ≠ 0) :
    ∃ π : Raw, Mixed (LakeCove71.shrink (pderiv 3 f))
      (-LakeCove71.shrink (LakeCove71.remainder f)) π := by
  apply mixed hg hd hs hl ht hw hv
  have hp : (pderiv 3 f).totalDegree ≤ 13 :=
    LakeCove71.total ((WeightCap.of_total ht).pd 3)
  have hw' : WeightCap Fin.val 2 (pderiv 3 f) := hw.pd 3
  have hx := LakeCove71.low_index (hp.trans_lt (by decide)) hw'
    (show 2 < (3 : Fin 4).val by decide)
  have hm : (2 : Fin 4) ∈ (pderiv 3 f).vars := by
    by_contra hh
    exact ha (pderiv_eq_zero_of_notMem_vars hh)
  have hmem : (2 : Fin 4) ∈
      (rename Fin.castSucc (LakeCove71.shrink (pderiv 3 f))).vars := by
    rwa [LakeCove71.unshrink hx]
  obtain ⟨j,hj,he⟩ := mem_image.mp (vars_rename _ _ hmem)
  have hj' : j = 2 := Fin.castSucc_injective 3 he
  subst j
  exact fun ht' => LakeCove71.absent ((LakeCove71.shrink_degree hp).trans_lt
    (by decide)) ht' hj
end Buckskin
end Koala73.Slices.Orbit.Soundings
end
end

/- SoundingsGraph71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset Soundings71
open ProximityPrize.Benchmark Koala73.Protocol Screen LakeRidge71
open scoped Classical _root_.Differential
variable {A H π : Raw} {p : Four} {n : ℕ} {w : Fin 4 → ℕ} {V : Motion w n K}
def view (A H : Raw) : Four →+* Rat :=
  eval₂Hom (ιR.comp C) (states A H)
theorem view_C (c : Polynomial K) : view A H (C c) = ιR (C c) := by
  simp [view]
theorem view_var (i : Fin 4) : view A H (MvPolynomial.X i) = states A H i := by
  simp [view]
theorem view_low (A H : Raw) (q : Raw) : view A H (rename Fin.castSucc q) = ιR q := by
  suffices (view A H).comp (rename Fin.castSucc).toRingHom = ιR from
    DFunLike.congr_fun this q
  ext1
  · apply RingHom.ext
    intro x
    change view A H (rename Fin.castSucc (C x)) = ιR (C x)
    rw [rename_C,view_C]
  · rename_i i
    change view A H (rename Fin.castSucc (MvPolynomial.X i)) = _
    rw [rename_X,view_var]
    fin_cases i <;> rfl
abbrev lead (p : Four) := LakeCove71.shrink (pderiv last p)
abbrev numerator (p : Four) := -LakeCove71.shrink (LakeCove71.remainder p)
structure Split (p : Four) (A H : Raw) : Prop where
  left : pderiv last p = rename Fin.castSucc A
  eq : p = MvPolynomial.X last * rename Fin.castSucc A - rename Fin.castSucc H
theorem split_of (ht : p.totalDegree ≤ 14) (hw : WeightCap Fin.val 5 p) :
    Split p (lead p) (numerator p) := by
  have hp := LakeCove71.total ((WeightCap.of_total ht).pd last)
  have hv : WeightCap Fin.val 2 (pderiv last p) := hw.pd last
  have hh := LakeCove71.low_index (hp.trans_lt (by decide)) hv
    (show 2 < last.val by decide)
  have he : LakeCove71.remainder p = p-MvPolynomial.X last*pderiv last p := rfl
  have hz : pderiv last (LakeCove71.remainder p) = 0 := by
    rw [he,map_sub,pderiv_mul,pderiv_eq_zero_of_notMem_vars hh,pderiv_X_self]
    ring
  have hf : (LakeCove71.remainder p).totalDegree < 2130706433 := by
    rw [he]
    exact (totalDegree_sub ..).trans_lt (max_lt (by omega)
      ((totalDegree_mul ..).trans_lt (by rw [totalDegree_X]; change (pderiv last p).totalDegree ≤ 13 at hp;omega)))
  have hu := LakeCove71.absent hf hz
  have hl : rename Fin.castSucc (lead p) = pderiv last p := LakeCove71.unshrink hh
  refine ⟨hl.symm,?_⟩
  rw [numerator,map_neg,LakeCove71.unshrink hu,hl,he]
  ring
namespace Mixed
variable (M : Mixed A H π)
include M
theorem solves (hs : Split p A H) : view A H p = 0 := by
  rw [hs.eq,map_sub,map_mul,view_var,view_low,view_low]
  change ιR H / ιR A * ιR A - ιR H = 0
  rw [div_mul_cancel₀ _ M.base_ne,sub_self]
theorem path (hs : Split p A H) (hv : Shape V p) :
    letI := (fieldRule A H).differential
    Track V (view A H) := by
  letI := (fieldRule A H).differential
  apply track hv _ (M.solves hs)
  · intro j hj
    rw [walk,stride,dite_eq_left (show j.val < last.val by unfold last at *;fin_cases j <;> first | decide | contradiction),
      map_mul,view_C,view_var,view_var,map_natCast,map_natCast,Nat.cast_add,Nat.cast_one]
    have hit := M.slot ⟨j.val,by unfold last at hj;fin_cases j <;> first | decide | contradiction⟩
    fin_cases j <;> first | exact hit.symm | contradiction
  intro c
  rw [view_C,view_C]
  exact M.coefficient c
end Mixed
end Koala73.Slices.Orbit.Soundings
end
end

/- SoundingsField71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 18500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset Soundings71
open ProximityPrize.Benchmark Koala73.Protocol Screen LakeRidge71
open scoped Classical _root_.Differential
variable {A H π : Raw} {p : Four} {E : Type} [Field E]
variable {η : Wide →+* E} {P : Ideal Wide}
abbrev lift4 : Four →+* Wide := MvPolynomial.map toGeneric
theorem map_low (q : Raw) : lift4 (rename Fin.castSucc q) = embed q :=
  map_rename toGeneric Fin.castSucc q
theorem move_up (hs : Split p A H) (hne : A ≠ 0)
    (he : η (lift4 p) = 0) (hi : Function.Injective (η.comp embed)) (θ : Rat →+* E)
    (hθ : ∀ q, θ (ιR q) = η (embed q)) :
    θ.comp (view A H) = η.comp lift4 := by
  ext1
  · apply RingHom.ext
    intro c
    change θ (view A H (C c)) = η (lift4 (C c))
    rw [view_C,hθ,←map_low,rename_C]
  · rename_i i
    change θ (view A H (MvPolynomial.X i)) = η (lift4 (MvPolynomial.X i))
    by_cases hj : i = last
    · subst i
      rw [view_var]
      change θ (ιR H / ιR A) = _
      have hn : η (embed A) ≠ 0 := (map_ne_zero_iff _ hi).mpr hne
      rw [map_div₀,hθ,hθ,div_eq_iff hn]
      rw [hs.eq,map_sub,map_mul,map_low,map_low,map_sub,map_mul] at he
      exact (sub_eq_zero.mp he).symm
    have hv : i.val < 3 := by unfold last at hj;fin_cases i <;> first | decide | contradiction
    let k : Fin 3 := ⟨i.val,hv⟩
    have hk : k.castSucc = i := Fin.ext rfl
    rw [←hk,←rename_X Fin.castSucc k,view_low,hθ,map_low]
theorem lift_exists (hp : P.IsPrime) (hd : 3 ≤ dim P)
    (hf : lift4 p ∈ P) (hs : pderiv last (lift4 p) ∉ P)
    (he : ∀ a, η a = 0 ↔ a ∈ P) (hl : Split p A H) (hne : A ≠ 0) :
    ∃ θ : Rat →+* E, ∀ q, θ (view A H q) = η (lift4 q) := by
  have hi := independent hp hd hf hs η he
  let θ : Rat →+* E := IsFractionRing.lift hi
  have hθ (q : Raw) : θ (ιR q) = η (embed q) := IsFractionRing.lift_algebraMap hi _
  exact ⟨θ,fun q => DFunLike.congr_fun (move_up hl hne ((he _).mpr hf) hi θ hθ) q⟩
end Koala73.Slices.Orbit.Soundings
end
end

/- SoundingsSeries71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset Soundings71
open ProximityPrize.Benchmark Koala73.Protocol Screen LakeRidge71
open scoped Classical _root_.Differential
variable {F : Type*} [Field F] [_root_.Differential F] {w : Fin 4 → ℕ} {n : ℕ} {V : Motion w n K}
def coeffs (f : K →+* F) (g : F) (i : ℕ) :=
  f ((i.factorial : K)⁻¹) * (_root_.Differential.deriv : F → F)^[i] g
theorem initial (f : K →+* F) (g : F) : coeffs f g 0 = g := by
  simp [coeffs]
theorem recur {f : K →+* F} (hf : ∀ c, (f c)′ = 0) (g : F) (i : ℕ) (hi : i+1 < 123300) :
    (coeffs f g i)′ = (i+1:F)*coeffs f g (i+1) := by
  have hc : ((i:K)+1) ≠ 0 := by
    have h := Early.fac7 (m:=i+1) (by omega)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h
    exact left_ne_zero_of_mul h
  have he : ((i:F)+1) ≠ 0 := by
    simpa using (map_ne_zero_iff _ f.injective).mpr hc
  rw [coeffs,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hf,mul_zero,add_zero,coeffs,
    Nat.factorial_succ,Function.iterate_succ_apply',Nat.cast_mul,Nat.cast_succ,mul_inv_rev,
    map_mul,map_inv₀ f ((i:K)+1),map_add,map_natCast,map_one]
  field_simp
def output (V : Motion w n K) (l : ℕ) : Wide :=
  C (baseF (l.factorial : K)⁻¹) * lift4 (V.follow (MvPolynomial.X 0) l)
variable {A H π : Raw} {p : Four} {E : Type} [Field E]
variable {η : Wide →+* E} {θ : Rat →+* E} {ρ : Generic →+* E}
namespace Mixed
variable (M : Mixed A H π)
theorem coef_map (hθ : ∀ q, θ (view A H q) = η (lift4 q)) (hρ : ∀ a, η (C a) = ρ a) (c : Polynomial K) :
    ρ (toGeneric c) = θ (ιR (C c)) := by
  have he := hθ (C c)
  rw [view_C,lift4,map_C,hρ] at he
  exact he.symm
include M in
theorem read (hs : Split p A H) (hv : Shape V p)
    (hθ : ∀ q, θ (view A H q) = η (lift4 q)) (hρ : ∀ a, η (C a) = ρ a) (j : ℕ) :
    letI := (fieldRule A H).differential
    η (output V j) = η (lift4 V.base) ^ j * θ (coeffs const (states A H 0) j) := by
  letI := (fieldRule A H).differential
  have he := follow (M.path hs hv) (MvPolynomial.X 0) j
  rw [output,map_mul,hρ,←hθ,he,view_var,map_mul,map_pow,hθ,coeffs,map_mul]
  have hc : ρ (baseF ((j.factorial:K)⁻¹)) = θ (const ((j.factorial:K)⁻¹)) :=
    coef_map hθ hρ _
  rw [hc]
  ring
end Mixed
end Koala73.Slices.Orbit.Soundings
end
end

/- SoundingsModel71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset Soundings71
open ProximityPrize.Benchmark Koala73.Protocol Screen LakeRidge71
open scoped Classical _root_.Differential
variable {w : Fin 4 → ℕ} {n : ℕ} {V : Motion w n K}
variable {A H π : Raw} {p : Four} {E : Type} [Field E]
variable {η : Wide →+* E} {θ : Rat →+* E} {ρ : Generic →+* E} {P : Ideal Wide}
namespace Mixed
theorem model (M : Mixed A H π) (hs : Split p A H) (hv : Shape V p)
    (hθ : ∀ q, θ (view A H q) = η (lift4 q)) (hρ : ∀ a, η (C a) = ρ a) :
    letI := (fieldRule A H).differential
    Nonempty (Model M.branch θ ρ (η (lift4 V.base)) (η ∘ output V)) := by
  letI := (fieldRule A H).differential
  have hn : η (lift4 V.base) ≠ 0 := by
    rw [←hθ,hv.base,hs.left,view_low]
    exact (map_ne_zero_iff _ θ.injective).mpr M.base_ne
  refine ⟨⟨const,time,coeffs const (states A H 0),M.fixed,M.tick,
    fun c => coef_map hθ hρ (Polynomial.C c),coef_map hθ hρ Polynomial.X,
    hn,fun j _ => M.read hs hv hθ hρ _,recur (f:=const) M.fixed _,?_⟩⟩
  rw [initial]
  exact M.has_pole
end Mixed
theorem equation_model {r : I → K} {g : Decoders} {t u : Finset K} {a : ℕ}
    (hg : Pond71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t) (hl : 34603829982375000 ≤ u.card)
    (ht : p.totalDegree ≤ 14) (hw : WeightCap Fin.val 5 p)
    (hv : ∀ z ∈ u, eval (jet g z) p = 0) (ha : pderiv 2 (pderiv 3 p) ≠ 0)
    (hV : Shape V p) (hp : P.IsPrime) (hP : 3 ≤ dim P)
    (hf : lift4 p ∈ P) (hb : lift4 V.base ∉ P)
    (η : Wide →+* E) (he : ∀ q, η q = 0 ↔ q ∈ P) (hρ : ∀ c, η (C c) = ρ c) :
    ∃ (_ : _root_.Differential Rat) (U : Branch Raw Rat) (θ : Rat →+* E),
      Nonempty (Model U θ ρ (η (lift4 V.base)) (η ∘ output V)) := by
  obtain ⟨π,M⟩ := Buckskin.mixed_partial hg hd hs hl ht hw hv ha
  have hz : pderiv last (lift4 p) ∉ P := by
    rw [hV.base,lift4,←pderiv_map] at hb
    exact hb
  have heq := split_of ht hw
  obtain ⟨θ,hθ⟩ := lift_exists hp hP hf hz he heq M.ne
  letI := (fieldRule (lead p) (numerator p)).differential
  exact ⟨_,M.branch,θ,M.model heq hV hθ hρ⟩
end Koala73.Slices.Orbit.Soundings
end
end

/- GaleMixed71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.GaleFlow71
open Geometry Geometry.Gale71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {f : LakeCove71.Quad}
theorem regular_count (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (ht : f.totalDegree ≤ 7) (hw : WeightCap Fin.val 5 f)
    (ha : pderiv 3 f ≠ 0) :
    (u.filter fun z => eval (jet g z) (pderiv 3 f) = 0).card < 72000000000000 := by
  let v := u.filter fun z => eval (jet g z) (pderiv 3 f) = 0
  have hs' : v ⊆ u := filter_subset _ _
  change v.card < _
  by_contra! hn
  have hp : (pderiv 3 f).totalDegree ≤ 6 := LakeCove71.total ((WeightCap.of_total ht).pd 3)
  have hw' : WeightCap Fin.val 2 (pderiv 3 f) := hw.pd 3
  have hx := LakeCove71.low_index (hp.trans_lt (by decide)) hw'
    (show 2 < (3 : Fin 4).val by decide)
  have hzero : LakeCove71.shrink (pderiv 3 f) = 0 := by
    apply sparseOn hg (hs'.trans hs) hd (edge_room hn)
      (by decide) (weight_limit_at (LakeCove71.shrink_degree hp)
        (LakeCove71.shrink_weight hw') (by decide))
    intro z hz
    exact (LakeCove71.shrink_eval hx g z).trans (mem_filter.mp hz).2
  apply ha
  rw [← LakeCove71.unshrink hx,hzero,map_zero]
end Koala73.Slices.Orbit.GaleFlow71
end
end

/- ShoalFull71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {f : Quad} {q : Series} {b w : ℕ}
theorem separate5 (ht : f.totalDegree ≤ b) (hb : b ≤ 48)
    (hw : WeightCap Fin.val w f) (hlo : 3 ≤ w) (hhi : w ≤ 5)
    (h : (3 : Fin 4) ∈ f.vars) :
    Fraction b w (shrink (pderiv 3 f)) (C (-3)*shrink (remainder f)) ∧
    ∀ (g : Decoders) (z : K), eval (LakeRidge71.jet g z) f = 0 →
      eval (jet g z) (C (-3)*shrink (remainder f)) =
        eval (jet g z) (shrink (pderiv 3 f)) * Polynomial.derivative (jet g z 2) := by
  have hd : pderiv 3 f ≠ 0 := fun he => absent (show f.totalDegree < 2130706433 by omega) he h
  have hp : (pderiv 3 f).totalDegree ≤ b-1 := total ((WeightCap.of_total ht).pd 3)
  have ht' : 0 < b := by
    by_contra! hz
    have h0 := degreeOf_le_totalDegree f 3
    exact (mem_vars_iff_degreeOf_ne_zero.mp h) (by omega)
  have hw' : WeightCap Fin.val (w-3) (pderiv 3 f) := hw.pd _
  have hn : (3 : Fin 4) ∉ (pderiv 3 f).vars :=
    low_index (hp.trans_lt (by omega)) hw' (show w-3 < (3 : Fin 4).val by change w-3 < 3;omega)
  have hd' : (remainder f).totalDegree ≤ b := by
    apply total
    exact (WeightCap.of_total ht).sub
      (((WeightCap.var _).mul (WeightCap.of_total hp)).mono (by omega))
  have hw'' : WeightCap Fin.val w (remainder f) :=
    hw.sub (((WeightCap.var _).mul hw').mono (by change 3+(w-3) ≤ w;omega))
  have hn' : (3 : Fin 4) ∉ (remainder f).vars := by
    apply absent (hd'.trans_lt (by omega))
    rw [remainder,map_sub,pderiv_mul,pderiv_X_self,pderiv_eq_zero_of_notMem_vars hn]
    ring
  constructor
  · refine ⟨?_,shrink_degree hp,shrink_weight hw',total ?_,(shrink_weight hw'').scal _⟩
    · intro he
      apply hd
      rw [←unshrink hn,he,map_zero]
    · exact (WeightCap.of_total (shrink_degree hd')).scal _
  intro g z hz
  rw [map_mul,eval_C,shrink_eval hn',shrink_eval hn,remainder,map_sub,map_mul,eval_X,hz]
  have hv : Polynomial.derivative (jet g z 2) = 3 * LakeRidge71.jet g z (3 : Fin 4) := by
    have h1 := DFunLike.congr_fun (Polynomial.hasseDeriv_comp 1 2) (g z)
    rw [Polynomial.hasseDeriv_one,add_comm 1,Nat.choose_one_right] at h1
    rw [LinearMap.comp_apply,LinearMap.smul_apply,nsmul_eq_mul] at h1
    norm_num at h1
    exact h1
  rw [hv]
  ring
end Koala73.Slices.Orbit.LakeCove71
end
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Shoal71
open Geometry Geometry.Gale71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {f : LakeCove71.Quad}
end Koala73.Slices.Orbit.Shoal71
end
end

/- SoundSample71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.SoundFlow71
open Geometry Geometry.Gale71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
abbrev At := J → Generic
abbrev Forms := MvPolynomial J Generic
abbrev Series := MvPolynomial J (Polynomial K)
abbrev ProductRing := MvPolynomial Corners Generic
abbrev wt : J → ℕ := fun _ => 1200
def rate (d : ℕ) := if 3 ≤ d then 146900 * 300 else 235900 * 300
abbrev whereJet (g : Decoders) (z : K) : At := atJet (k:=3) g z
theorem pos (i : J) : 0 < wt i := by change 0 < 1200; decide
theorem wchar (i : J) : (wt i : Generic) ≠ 0 :=
  fun hz => Nat.not_dvd_of_pos_of_lt (pos i) (by decide : 1200 < 2130706433)
    ((CharP.cast_eq_zero_iff _ 2130706433 _).mp hz)
theorem lift_cost {p : Forms} {e f : ℕ}
    (hd : WeightCap (fun _ => 1) e p) (hi : WeightCap Fin.val f p)
    (h₁ : 1200*e ≤ 12*n) (h₂ : 1200*f ≤ 6*n) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ n ∧ tile Q = pull wt c p := by
  apply tile_lift
  · exact (WeightCap.power (a:=fun _ => 1) (t:=wt) (hd.scale 1200) c).mono h₁
  · exact (WeightCap.power (a:=Fin.val) (t:=wt) (hi.scale 1200) c).mono h₂
structure Grid (g : Decoders) (t : Finset K) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated (rate (dim P)) (T.image tilePoint) P
  projected : ∀ x ∈ T, ∃ z ∈ t, Geometry.project wt c x = whereJet g z
theorem grid (hg : Pond71 r g t a) (hs : u ⊆ t)
    (hl : 127987000000000000 ≤ u.card) {f : Series}
    (hn : f ≠ 0) (ht : f.totalDegree ≤ 7) (hi : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (jet g z) f = 0) :
    Nonempty (Grid g u) := by
  obtain ⟨c,T,hT,hproj⟩ := full_fibres pos wchar (u.image (whereJet g))
  rw [card_image_of_injOn ((LakeRidge71.injective hg.toPacket).mono
    (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hT
  let p : ℕ → ℚ := fun i => allowance rate i
  have hr (i : ℕ) : 0 < rate i := by unfold rate;split <;> decide
  have hp (i : ℕ) : 0 < p i := by unfold p;exact_mod_cast allowance_pos rate hr i
  have hc : allowance rate 3 * 1202400 < T.card := by
    rw [hT]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, wt i) hl)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  let F := pull wt c (MvPolynomial.map toGeneric f)
  have hF : F ≠ 0 :=
    (map_ne_zero_iff _ (pull_injective _ pos _)).mpr
      ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
  have h₁ : WeightCap (fun _ => 1) 8400 F :=
    WeightCap.power (a:=fun _ => 1) (t:=wt) (((WeightCap.of_total ht).mapped toGeneric).scale 1200) c
  have h₂ : WeightCap Fin.val 6000 F :=
    WeightCap.power (a:=Fin.val) (t:=wt) ((hi.mapped toGeneric).scale 1200) c
  have hf : ∀ x ∈ T, eval x F = 0 := by
    intro x hx
    obtain ⟨z,hz,hx'⟩ := mem_image.mp (hproj x hx)
    rw [show F = _ from rfl,eval_pull,←hx']
    exact (to_curve g z f).trans (by rw [hv z hz,map_zero])
  obtain ⟨P,hcl,_⟩ := surface_choose (T:=T) (p:=p) hF h₁ h₂ hf (by simp [p,allowance]) hp
    (by unfold p;exact_mod_cast hc)
  have hv : Concentrated (rate (dim P)) (T.image tilePoint) P := by
    refine ⟨p,hp,?_,hcl⟩
    change (allowance rate (dim P - 1) : ℚ) * rate (dim P) ≤ allowance rate (dim P)
    suffices hh : allowance rate (dim P - 1) * rate (dim P) = allowance rate (dim P)
      by exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  refine ⟨⟨c,T,P,hv,?_⟩⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := mem_image.mp (hproj x hx)
  exact ⟨z,hz,he.symm⟩
end Koala73.Slices.Orbit.SoundFlow71
end
end

/- SoundGrid71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.SoundFlow71
open Geometry Geometry.Gale71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
namespace Grid
variable (V : Grid g t)
abbrev population := V.T.image (tilePoint)
abbrev sample := sites V.population V.P
def labels : Finset K := t.filter fun z =>
  ∃ x, tilePoint x ∈ V.sample ∧ Geometry.project wt V.c x = whereJet g z
theorem sub : V.labels ⊆ t := filter_subset _ _
theorem labelled (y : Corners → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = tilePoint x ∧ Geometry.project wt V.c x = whereJet g z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
include V in
theorem large : ((12:ℕ) : ℚ) < (rate (dim V.P) : ℚ) := by unfold rate;split <;> norm_num
include V in
theorem one_lt : 1 < (rate (dim V.P) : ℚ) := by unfold rate;split <;> norm_num
include V in
theorem pay_pos : 0 < (rate (dim V.P) : ℚ) := by unfold rate;split <;> norm_num
theorem inhabited : V.labels.Nonempty := by
  obtain ⟨x,hx⟩ := V.dense.samples V.pay_pos
  obtain ⟨z,hz,_⟩ := V.labelled x hx
  exact ⟨z,hz⟩
def floor : Ideal (Forms) := V.P.comap (pushTile)
def locus : Ideal (Forms) := downstairs wt V.c V.floor
variable {p : Forms}
theorem on {z : K} (hp : p ∈ V.locus) (hz : z ∈ V.labels) :
    eval (whereJet g z) p = 0 := by
  obtain ⟨x,hx,he⟩ := (mem_filter.mp hz).2
  have hv := (mem_filter.mp hx).2 _ (show pushTile (pull wt V.c p) ∈ V.P from hp)
  rwa [aeval_eq_eval,tile_back,eval_pull,he] at hv
theorem identity (ht : WeightCap (fun _ => 1) 7 p) (hi : WeightCap Fin.val 5 p)  (hv : ∀ z ∈ V.labels, eval (whereJet g z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := lift_cost (n:=1000) ht hi (by decide) (by decide) V.c
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,tile_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt (show 1000 < rate (dim V.P) by unfold rate;split <;> decide)
  have hm' := tile_mod V.dense V.one_lt V.large Q
  rw [hq] at hm'
  change pushTile (pull wt V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ pos]
  let g : Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (pushTile) le_rfl
  have hg (p : Forms) : g (Ideal.Quotient.mk V.floor p) =
      Ideal.Quotient.mk V.P (pushTile p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk V.floor (tile P),?_⟩
    exact (Ideal.Quotient.eq.mpr (tile_mod V.dense V.one_lt V.large P)).symm
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change pushTile (u-v) ∈ V.P
    rwa [map_sub]
theorem different (y : K) : ∃ z ∈ V.labels, g z ≠ g y := by
  by_contra! hn
  have hv : 0 < dim V.locus := V.dense.positive.trans_eq V.dim_locus.symm
  obtain ⟨i,hi⟩ := Screen.varying hv (whereJet g)
  apply hi y
  apply V.identity
  · exact ((WeightCap.var _).mono (by decide)).sub ((WeightCap.const _).mono (by decide))
  · exact ((WeightCap.var _).mono (show i.val ≤ 5 by omega)).sub
      ((WeightCap.const _).mono (by decide))
  intro z hz
  have he : whereJet g z = whereJet g y := by
    funext l; simp [whereJet,atJet,jet,hn z hz]
  rw [map_sub,eval_X,eval_C,he,sub_self]
end Grid
end Koala73.Slices.Orbit.SoundFlow71
end
end

/- SoundMotion71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.SoundFlow71
open Geometry Geometry.Gale71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
open Motion
def axis : Bool → J → ℕ
  | false => fun _ => 1
  | true => Fin.val
def pace : Bool → ℕ
  | false => 6
  | true => 3
def rise : Bool → ℕ
  | false => 0
  | true => 1
abbrev top : J := Fin.last 3
structure Equation (p : Series) : Prop where
  degree : p.totalDegree ≤ 7
  index : WeightCap Fin.val 5 p
  bare : pderiv top (pderiv top p) = 0
variable {p : Series}
namespace Equation
variable (h : Equation p)
theorem move (i : Bool) (j : J) :
    WeightCap (axis i) (axis i j+rise i) (stride top j) := by
  rw [stride]
  split
  · refine ((WeightCap.var (w:=axis i) _).scal _).mono ?_
    cases i <;> simp [axis,rise]
  exact WeightCap.zero
theorem shift (i : Bool) {q : Series} (hc : WeightCap (axis i) n q) :
    WeightCap (axis i) (n+rise i) (along (stride top) q) := by
  apply ((hc.via (dotC_support q)).mono (Nat.le_add_right ..)).add
  apply WeightCap.sum
  intro j _
  exact hc.pd_mul j (move i j)
include h in
theorem den (i : Bool) :
    WeightCap (axis i) (pace i - rise i) (pderiv top p) := by
  cases i
  · exact (WeightCap.of_total h.degree).pd top
  · exact h.index.pd top
include h in
theorem num (i : Bool) :
    WeightCap (axis i) (axis i top + pace i - rise i) p := by
  cases i
  · exact WeightCap.of_total h.degree
  · exact h.index
def field (h : Equation p) (i : Bool) : Motion (axis i) (pace i) K where
  base := pderiv top p
  drift := along (stride top) (pderiv top p)
  vector := Motion.topStep top (stride top) p
  low := (h.den i).mono (Nat.sub_le ..)
  low' := (shift i (h.den i)).mono (by cases i <;> decide)
  steps := by
    intro j
    rw [Motion.topStep]
    split
    next he =>
      subst j
      exact (shift i (h.num i)).neg.mono (by cases i <;> decide)
    · exact ((move i j).mul (h.den i)).mono (by cases i <;> simp [rise,pace])
theorem path (h : Equation p) (he : eval (jet g z) p = 0) :
    (h.field false).Path (jet g z) := by
  let i := top
  let x := jet g z (k:=3)
  let v := stride i
  have hi : v i = 0 := stride_zero i
  have hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j) := by
    have hcurve : curve i g z = x := by
      funext j
      unfold curve
      rw [ite_eq_left (show j.val ≤ i.val from Nat.le_of_lt_succ j.isLt)]
    rw [← hcurve]
    exact stride_eval i g z
  have hz : eval x p = 0 := he
  constructor
  · change eval x (along v (pderiv i p)) = Polynomial.derivative (eval x (pderiv i p))
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) (pderiv i p)
    rw [←he,along,along,map_add,map_add,map_sum,map_sum]
    apply congrArg (_ + ·)
    refine sum_congr rfl fun j _ => ?_
    by_cases hx : j = i
    · rw [hx,show pderiv i (pderiv i p) = 0 from h.bare,zero_mul,zero_mul]
    rw [map_mul,map_mul,hs j hx]
    simp [u]
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
end Equation
end Koala73.Slices.Orbit.SoundFlow71
end
end

/- InletRows71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala73.Inlet71
open Soundings71 Finset
open scoped Classical _root_.Differential
variable {F ι : Type*} [Field F] {n k : ℕ} {v r c : ι → F} {h : ℕ → F}
variable {T : Finset ι}
def line (k : ℕ) (v r c : ι → F) (h : ℕ → F) (i : ℕ) (t : ι) :=
  if i < k then -(c t * r t) * v t ^ (k-(i+1)) else test v r c h (i-k) t
theorem central (k : ℕ) (t : ι) :
    line k v r c h k t = c t * (v t)⁻¹ * (h 0 - r t) := by
  simp [line,test,term_zero,mul_assoc]
variable [_root_.Differential F]
theorem advance (hv : ∀ t ∈ T, (v t)′ = -1) (hr : ∀ t ∈ T, (r t)′ = 0)
    (hc : ∀ t ∈ T, (c t)′ = 0)
    (hj : ∀ i, i+1 < n → (h i)′ = (i+1:F)*h (i+1))
    (k : ℕ) (i : ℕ) (hi : i+1 < n) :
    ∃ a : F, ∀ t ∈ T, (line k v r c h i t)′ = a * line k v r c h (i+1) t := by
  by_cases he : i+1 < k
  · refine ⟨-((k-(i+1):ℕ):F),?_⟩
    intro t ht
    rw [line,line,ite_eq_left (by omega : i<k),ite_eq_left he,Derivation.leibniz,map_neg,Derivation.leibniz,
      Derivation.leibniz_pow,hc t ht,hr t ht,hv t ht]
    simp only [smul_eq_mul,nsmul_eq_mul,show k-(i+1)-1=k-(i+1+1) by omega]
    ring
  by_cases he' : i < k
  · refine ⟨0,?_⟩
    intro t ht
    rw [line,ite_eq_left he',show k-(i+1)=0 by omega,pow_zero,mul_one,map_neg,
      Derivation.leibniz,hc t ht,hr t ht,smul_zero,smul_zero,add_zero,neg_zero,zero_mul]
  refine ⟨(↑(i-k:ℕ)+1:F),?_⟩
  intro t ht
  rw [line,line,ite_eq_right he',ite_eq_right he,show i+1-k=i-k+1 by omega,test,test,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,hc t ht,term_step (v:=v t) _ (hv t ht) (hr t ht) hj _ (by omega)]
  · ring
  intro hz
  have h0 := hv t ht
  rw [hz,map_zero] at h0
  exact one_ne_zero (neg_eq_zero.mp h0.symm)
end Koala73.Inlet71
end
end

/- InletWitness71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Koala73.Inlet71
open Window Soundings71 Polynomial Finset
open scoped Classical
variable {F ι : Type*} [Field F] {n k e d m : ℕ} {v r : ι → F} {h : ℕ → F}
variable {T : Finset ι} {p : Polynomial F}
def witness (T : Finset ι) (v r : ι → F) (p : Polynomial F) (k i : ℕ) (x : ι) :=
  dual T v x * (v x)⁻¹^(i+1) * (v x^k * (eval (v x) p - r x))
theorem exact_rows (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (hs : (T.filter fun x => eval (v x) p ≠ r x).card = m) (k : ℕ) :
    (rows m T (witness T v r p k) v).det ≠ 0 := by
  let q (x : ι) := v x^k * (eval (v x) p - r x)
  have he : (T.filter fun x => q x ≠ 0).card = m := by
    rw [←hs]
    congr 1
    exact filter_congr fun x hx => by simp [q,pow_ne_zero k (hn x hx),sub_eq_zero]
  convert exact_support q hv hn he using 2
  ext i j
  simp only [rows,witness,q,Matrix.of_apply]
  exact sum_congr rfl fun _ _ => by ring
theorem vanish (hv : Function.Injective v) (hd : p.natDegree ≤ d)
    (ht : k+e+d ≤ T.card) {i j : ℕ} (hi : i < k) (hj : j < e) :
    ∑ x ∈ T, dual T v x * v x ^ (k-(i+1)+j) * eval (v x) p = 0 := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro l hl
  have := mem_range.mp hl
  have hh := zero_moment (T:=T) (n:=k-(i+1)+j+l) hv (by omega)
  rw [←mul_zero (p.coeff l),←hh,mul_sum]
  exact sum_congr rfl fun x _ => by rw [pow_add _ _ l];ring
theorem coincide (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (hd : p.natDegree ≤ d) (ht : k+e+d ≤ T.card) (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < e) :
    ∑ t ∈ T, line k v r (dual T v) h i t * v t ^ j =
    ∑ t ∈ T, witness T v r p k i t * v t ^ j := by
  rw [←add_zero (∑ t ∈ T, line k v r (dual T v) h i t * v t ^ j),←vanish hv hd ht hi hj,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have he : v x ^ (k-(i+1)) = v x ^ k * (v x)⁻¹ ^ (i+1) := by
    rw [inv_pow,pow_sub₀ _ (hn x hx) hi]
  rw [line,ite_eq_left hi,pow_add,he,witness]
  ring
end Koala73.Inlet71
end
end

/- InletMap71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace Koala73.Inlet71
open Window Soundings71 MvPolynomial Finset
open scoped Classical
variable {K F σ ι : Type*} [Field K] [Field F] {n e d k m : ℕ}
variable {T : Finset ι} {v r : ι → K}
variable {p : ι → MvPolynomial σ K} {B : MvPolynomial σ K} {G : ℕ → MvPolynomial σ K}
variable {h : ℕ → F} {ρ : K →+* F} {φ : MvPolynomial σ K →+* F}
theorem top (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (ht : e+k+d ≤ T.card) (i j : Fin e) (hi : i.val < k) :
    raw e T v (twist k v (tests d v r B G)) i j =
      -(C (target T v r i (j.val+k)) * B^d) := by
  rw [shifted,raw_tests,sum_eq_zero,zero_sub]
  intro l hl
  have := mem_range.mp hl
  rw [moment_zero hv hn _ _ (by dsimp;omega) (by dsimp;omega),map_zero,zero_mul]
theorem bottom (hn : ∀ x ∈ T, v x ≠ 0) (i j : Fin e) (hi : k ≤ i.val) :
    raw e T v (twist k v p) i j =
      raw e T v p ⟨i.val-k,by omega⟩ j := by
  simp only [raw,Matrix.of_apply,twist]
  apply sum_congr rfl
  intro x hx
  have he : (v x)⁻¹^(i.val+1) * (v x)^k = (v x)⁻¹^(i.val-k+1) := by
    rw [show i.val+1=(i.val-k+1)+k by omega,pow_add,mul_assoc,inv_pow (v x) k,
      inv_mul_cancel₀ (pow_ne_zero _ (hn x hx)),mul_one]
  rw [←he]
  simp only [map_mul]
  ring
theorem fixed {i : ℕ} (hn : ∀ x ∈ T, v x ≠ 0) (hi : i < k) (j : ℕ) :
    (∑ x ∈ T, line k (ρ ∘ v) (ρ ∘ r) (ρ ∘ dual T v) h i x * (ρ (v x))^j) =
      -ρ (target T v r i (j+k)) := by
  rw [target,map_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro x hx
  have he : v x ^ (k-(i+1)) = v x ^ k * (v x)⁻¹ ^ (i+1) := by
    rw [inv_pow,pow_sub₀ _ (hn x hx) hi]
  simp only [line,ite_eq_left hi,Function.comp_apply]
  rw [←map_pow,he]
  simp only [map_mul,pow_add,map_pow]
  ring
theorem map_rows (hφ : ∀ a, φ (C a) = ρ a)
    (hg : ∀ l < e, φ (G l) = φ B ^ l * h l) (hv : Function.Injective v)
    (hn : ∀ x ∈ T, v x ≠ 0) (hd : e ≤ d+1) (ht : e+k+d ≤ T.card) :
    φ.mapMatrix (raw e T v (twist k v (tests d v r B G))) =
      (φ B ^ d) • rows e T (line k (ρ ∘ v) (ρ ∘ r) (ρ ∘ dual T v) h) (ρ ∘ v) := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases hi : i.val < k
  · rw [top hv hn ht i j hi,map_neg,map_mul,hφ,map_pow]
    simp only [rows,Matrix.of_apply,Function.comp_apply]
    rw [fixed hn hi]
    ring
  have he := Soundings71.match_raw (r:=r) hφ hg hv hn hd (by omega)
  have hf := congrArg (fun A : Matrix (Fin e) (Fin e) F => A ⟨i.val-k,by omega⟩ j) he
  rw [bottom hn i j (by omega)]
  simpa only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,rows,
    Matrix.of_apply,line,ite_eq_right hi] using hf
end Koala73.Inlet71
end
end

/- InletExtension71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Inlet71
open Soundings71 Window Finset MvPolynomial
open scoped Classical _root_.Differential
variable {F E k ι R σ : Type*} [Field F] [Field E] [Field k]
    {v r : ι → k} {v' r' : ι → F} {T : Finset ι} {e d b m : ℕ}
    {ρ : k →+* E} {θ : F →+* E} {h : ℕ → F}
    {φ : MvPolynomial σ k →+* E} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
theorem extended_rows (hv : ∀ i, ρ (v i) = θ (v' i)) (hr : ∀ i, ρ (r i) = θ (r' i)) :
    rows e T (line b (ρ ∘ v) (ρ ∘ r) (ρ ∘ dual T v) (θ ∘ h)) (ρ ∘ v) =
      θ.mapMatrix (rows e T (line b v' r' (dual T v') h) v') := by
  ext i j
  simp only [rows,line,test,term,dual,Matrix.of_apply,Function.comp_apply,RingHom.mapMatrix_apply,
    Matrix.map_apply,map_sum,map_prod,map_inv₀,map_mul,map_pow,map_sub,map_neg,hv,hr,apply_ite]
variable [_root_.Differential F] [CommRing R] [IsDomain R] [WfDvdMonoid R]
theorem short_ext (U : Branch R F) {x : F}
    (hv : Function.Injective v) (hv' : ∀ i ∈ T, v i ≠ 0)
    (hφ : ∀ a, φ (C a) = ρ a) (hB : φ B ≠ 0)
    (hG : ∀ l < e, φ (G l) = φ B ^ l * θ (h l))
    (hvd : ∀ i, ρ (v i) = θ (v' i)) (hrd : ∀ i, ρ (r i) = θ (r' i))
    (hx : x′ = 1) (hvD : ∀ i ∈ T, (v' i)′ = -1) (hr : ∀ i ∈ T, (r' i)′ = 0)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ 16*T.card → (i:F) ≠ 0)
    (hj : ∀ i, i+1 < e → (h i)′ = (i+1:F)*h (i+1))
    (hu : U.unit (U.ρ U.A * (((h 0)′)′)′))
    (he : b < e) (hd : e ≤ d+1) (ht : e+b+d ≤ T.card)
    {p : Polynomial F} (hp : p.natDegree ≤ d)
    (hs : (T.filter fun x => p.eval (v' x) ≠ r' x).card = m) (hm : b ≤ m) (hm' : m ≤ e) :
    φ (mat d e b T v r B G).det ≠ 0 := by
  have hq := congrArg φ (scale (e:=e) (k:=b) (B:=B) (G:=G) (c:=r) hv hv' he.le ht)
  rw [map_mul,map_mul,map_pow,map_pow,map_pow, RingHom.map_det φ (raw e _ _ _),
    map_rows (h:=θ ∘ h) hφ hG hv hv' hd ht,Matrix.det_smul] at hq
  intro hz
  rw [hz,mul_zero] at hq
  refine mul_ne_zero (pow_ne_zero _ hB) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hB)) ?_) hq.symm
  rw [extended_rows hvd hrd,←RingHom.map_det]
  apply (map_ne_zero_iff _ θ.injective).mpr
  have hi : Function.Injective v' := by
    intro i j hij
    apply hv
    exact ρ.injective (by rw [hvd,hvd,hij])
  have hn (i : ι) (hi : i ∈ T) : v' i ≠ 0 := by
    apply (map_ne_zero_iff _ θ.injective).mp
    rw [←hvd]
    exact (map_ne_zero_iff _ ρ.injective).mpr (hv' _ hi)
  have hc : ∀ i ∈ T, (dual T v' i)′ = 0 := by
    intro i hi
    simpa only [RingHom.id_apply] using Geometry.dual_fixed (ρ:=RingHom.id F) (v:=v') hvD i hi
  exact Inlet.nonsingular (k:=b) U hx hvD hi hn hchar hr hc
    (fun _ hx => dual_ne hi hx) (advance hvD hr hc hj b) (fun t _ => central b t) hu
    hm hm' he (by omega) (exact_rows hi hn hs b)
    (fun i hi' j hj' => coincide hi hn hp (show b+e+d ≤ T.card by omega) i hi' j (hj'.trans_le hm'))
end Koala73.Inlet71
end
end

/- InletBill71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter Window Soundings71
open scoped Classical _root_.Differential
variable {σ k ι L F E R : Type*} [Field k] [Field F] [Field E] [_root_.Differential F]
    [CommRing R] [IsDomain R] [WfDvdMonoid R]
variable {c : Finset L} {P : Ideal (MvPolynomial σ k)} {j : L → σ → k}
    {w : σ → ℕ} {S : Finset ι} {A : L → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ} {ρ : k →+* E} {φ : MvPolynomial σ k →+* E}
    {h : ℕ → F} {x : F}
theorem charge (ha : 0 < a) (hm : m ≤ 12*a) (hn : n ≤ 2*a)
    {M : ℚ} (hw : 146900*(a:ℚ) ≤ M)
    (hx : M*(18325:ℕ) ≤ ↑(102000*m + spanCost (102000-28644)*n) + 1) : False := by
  have hq := span_le (102000-28644)
  have hl : 102000*m + spanCost (102000-28644)*n ≤
      102000*(12*a) + 1345275684*(2*a) :=
    Nat.add_le_add (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul (by omega) hn)
  have he : M*(18325:ℕ) ≤ ↑(102000*(12*a) + 1345275684*(2*a)) + 1 :=
    hx.trans (add_le_add_left (by exact_mod_cast hl) _)
  have hu : 1 ≤ (a : ℚ) := by exact_mod_cast ha
  push_cast at he
  linarith only [hu,he,hw]
variable [DecidableEq ι]
theorem Weights.shifted_zero (W : Weights c j w P 262144)
    (hw : S.card = 262144) (hs : ∀ z ∈ c, A z ⊆ S)
    (hlo : ∀ z ∈ c, 178469 ≤ (A z).card)
    (ha : 0 < a) (hm : m ≤ 12*a) (hn : n ≤ 2*a)
    (htot : 146900*(a : ℚ) ≤ W.total)
    (v r : ι → k) (hv : Function.Injective v) (hv' : ∀ i ∈ S, v i ≠ 0)
    (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests d v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ d, WeightCap w (m+l*n) (G l))
    (hd : d ≤ 131500) : (Inlet71.mat d 102000 28644 S v r B G).det ∈ P := by
  by_contra h
  have ht := W.cut h (Inlet71.price (by decide) hc hg) (fun _ => 18325) (by intros;decide) (by
    intro z hz
    apply Inlet71.local_order hv hv' (by decide) (by omega) (hb z hz)
    have hs' : (S.filter fun i => eval (j z) (tests d v r B G i) ≠ 0) = S \ A z := by
      ext i
      rw [Finset.mem_filter,Finset.mem_sdiff]
      exact and_congr_right fun hi => not_congr (he z hz i hi)
    rw [hs',card_sdiff_of_subset (hs z hz)]
    have := hlo z hz
    omega)
  rw [←sum_mul] at ht
  exact charge ha hm hn htot ht
end Koala73.Geometry
end
end

/- InletTransfer71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter Window Soundings71
open scoped Classical _root_.Differential
variable {σ k ι L F E R : Type*} [Field k] [Field F] [Field E] [_root_.Differential F]
    [CommRing R] [IsDomain R] [WfDvdMonoid R]
variable {c : Finset L} {P : Ideal (MvPolynomial σ k)} {j : L → σ → k}
    {w : σ → ℕ} {S : Finset ι} {A : L → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ} {ρ : k →+* E} {φ : MvPolynomial σ k →+* E}
    {h : ℕ → F} {x : F}
variable {θ : F →+* E} {v' r' : ι → F}
variable [DecidableEq ι]
theorem Weights.inlet_transfer (W : Weights c j w P 262144)
    (hw : S.card = 262144) (hs : ∀ z ∈ c, A z ⊆ S)
    (hlo : ∀ z ∈ c, 178469 ≤ (A z).card)
    (ha : 0 < a) (hm : m ≤ 12*a) (hn : n ≤ 2*a)
    (htot : 146900*(a : ℚ) ≤ W.total)
    (v r : ι → k) (hv : Function.Injective v) (hv' : ∀ i ∈ S, v i ≠ 0)
    (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests d v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ d, WeightCap w (m+l*n) (G l))
    (hd : d ≤ 131500) (hd' : 123300 ≤ d+1)
    (U : Branch R F) (ht : ∀ p ∈ P, φ p = 0)
    (hφ : ∀ a, φ (C a) = ρ a) (hB : φ B ≠ 0)
    (hG : ∀ l < 123300, φ (G l) = φ B ^ l * θ (h l))
    (hvd : ∀ i, ρ (v i) = θ (v' i)) (hrd : ∀ i, ρ (r i) = θ (r' i))
    (hx : x′ = 1) (hvD : ∀ i ∈ S, (v' i)′ = -1) (hr : ∀ i ∈ S, (r' i)′ = 0)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ 4194304 → (i:F) ≠ 0)
    (hj : ∀ i, i+1 < 123300 → (h i)′ = (i+1:F)*h (i+1))
    (hu : U.unit (U.ρ U.A * (((h 0)′)′)′))
    {p : Polynomial F} (hp : p.natDegree ≤ d) {q : ℕ}
    (hq : (S.filter fun i => p.eval (v' i) ≠ r' i).card = q)
    (hl : 28644 ≤ q) (hupp : q ≤ 102000) : False := by
  have hz := W.shifted_zero hw hs hlo ha hm hn htot v r hv hv' hb he hc hg hd
  exact Inlet71.short_ext (e:=102000) (b:=28644) (d:=d) (T:=S) (r:=r) (r':=r') (h:=h)
    (θ:=θ) (ρ:=ρ) (φ:=φ) (B:=B) (G:=G) U hv hv' hφ hB
    (fun l hl => hG l (by omega)) hvd hrd hx hvD hr
    (fun j hj hl => hchar j hj (by rw [hw] at hl;exact hl))
    (fun i hi => hj i (by omega)) hu (by decide) (by omega) (by omega)
    hp hq hl hupp (ht _ hz)
end Koala73.Geometry
end
end

/- InletScreen71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol Screen LakeScreen71 Soundings71
open scoped Polynomial Classical _root_.Differential
variable {r : I → K} {g : Decoders} {t u : Finset K} {a m n s : ℕ}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
variable {L E R : Type} [Field L] [Field E] [_root_.Differential L]
    [CommRing R] [IsDomain R] [WfDvdMonoid R]
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ}
theorem inlet_distribution (hg : Packet r g t a) (hd : a ≤ 131500)
    (hfull : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hs : u ⊆ t)
    (hc : OnCurve x g u B G 131500)
    (hμ : 0 < s) (hm : m ≤ 12*s) (hn : n ≤ 2*s)
    (hB : WeightCap v n B) (hG : ∀ l ≤ 131500, WeightCap v (m+l*n) (G l))
    (hbu : ∀ z ∈ u, eval (x z) B ≠ 0)
    (i : J) (hi : v i ≤ m) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (W : Weights u x v P 262144) (hw : 146900*(s : ℚ) ≤ W.total)
    (U : Branch R L) (θ : L →+* E) (ρ : Generic →+* E)
    (φ : Forms J →+* E) (hφ : ∀ a, φ (C a) = ρ a) (ht : ∀ p ∈ P, φ p = 0)
    (M : Model U θ ρ (φ B) (φ ∘ G)) : False := by
  have hL (z : K) : WeightCap v m (MvPolynomial.X i - C (x z i)) :=
    ((WeightCap.var (w := v) _).mono hi).sub ((WeightCap.const _).mono (Nat.zero_le _))
  have ha (z : K) (hz : z ∈ u) : 1000*W.m z ≤ W.total := by
    have he := W.atom (by decide) (hv z) (hL z) hz (by rw [map_sub,eval_X,eval_C,sub_self])
    have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hμ
    have hm' : (m : ℚ) ≤ 12*s := by exact_mod_cast hm
    linarith only [he,hw,hs',hm']
  let v' := fun i => M.base (P1.node i) - M.time
  have hvd (i : I) : ρ (shift i) = θ (v' i) := by
    rw [shift,map_sub,M.commute,M.shift,←map_sub]
  have hvD (i : I) (_ : i ∈ (univ : Finset I)) : (v' i)′ = -1 := by
    unfold v'
    rw [map_sub,M.fixed,M.clock,zero_sub]
  have hchar (j : ℕ) (hj : 0 < j) (hl : j ≤ 4194304) : (j:L) ≠ 0 := by
    have hK : (j:K) ≠ 0 := fun he => Nat.not_dvd_of_pos_of_lt hj (by omega : j < 2130706433)
      ((CharP.cast_eq_zero_iff _ 2130706433 _).mp he)
    simpa only [map_natCast] using (map_ne_zero_iff _ M.base.injective).mpr hK
  obtain ⟨y,hy⟩ := except_one71 hg hd
  have hpos : 0 < W.total := lt_of_lt_of_le (by positivity) hw
  have hex : ∃ z ∈ u, z ≠ y := by
    by_contra! hn'
    have he : u ⊆ {y} := fun z hz => mem_singleton.mpr (hn' z hz)
    rcases eq_empty_or_nonempty u with h0|⟨z,hz⟩
    · simp [Weights.total,h0] at hpos
    have hu : u = {z} := by
      rw [hn' z hz]
      exact Subset.antisymm he (singleton_subset_iff.mpr ((hn' z hz) ▸ hz))
    have ha' := ha z hz
    have heq : W.total = W.m z := by simp [Weights.total,hu]
    linarith only [hpos,ha',heq]
  obtain ⟨z,hz,hz'⟩ := hex
  have hz₁ := hy z (hs hz) hz'
  have hz₂ := hfull z (hs hz)
  let p := ((g z).map M.base).comp (Polynomial.X + Polynomial.C M.time)
  have hp : p.natDegree ≤ 131500 := by
    unfold p
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C,mul_one]
    exact Polynomial.natDegree_map_le.trans ((hg.degree z (hs hz)).trans hd)
  have heq : (univ.filter fun i => p.eval (v' i) ≠ M.base (r i)) = univ \ marks r (g z) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_sdiff,marks,mem_univ,true_and,p,v',
      Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,sub_add_cancel,
      Polynomial.eval_map_apply,ne_eq,M.base.injective.eq_iff]
  have hm' := congrArg Finset.card heq
  rw [card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index] at hm'
  have hl : 28644 ≤ 262144 - (marks r (g z)).card := by omega
  have hupp : 262144 - (marks r (g z)).card ≤ 102000 := by omega
  exact W.inlet_transfer (S:=univ) (A:=fun z => marks r (g z))
    (by rw [card_univ,IRSProfile.card_index]) (fun _ _ => subset_univ _)
    (fun z hz => hfull z (hs hz)) hμ hm hn hw shift (baseF ∘ r) shift_inj
    (fun i _ => shift_ne i) hbu (fun z hz i _ => on_marks71 hg hd hs hc hz (hbu z hz) i)
    hB hG (by decide) (by decide) U ht hφ M.nonzero M.read hvd
    (fun i => M.commute (r i)) M.clock hvD (fun i _ => M.fixed (r i)) hchar M.steps M.pole
    hp hm' hl hupp
end Koala73.Slices.Orbit.Soundings
end
end

/- InletLift71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Soundings
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol Screen LakeScreen71 Soundings71
open scoped Polynomial Classical _root_.Differential
variable {r : I → K} {g : Decoders} {t u : Finset K} {a m n s : ℕ}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
variable {L E R : Type} [Field L] [Field E] [_root_.Differential L]
    [CommRing R] [IsDomain R] [WfDvdMonoid R]
theorem inlet_lift {σ : Type} [Finite σ] {s : ℕ}
    (hg : Packet r g t a) (hd : a ≤ 131500) (hfull : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hs : u ⊆ t)
    (hc : OnCurve x g u B G 131500)
    (hμ : 0 < s) (hm : m ≤ 12*s) (hn : n ≤ 2*s)
    (hv : ∀ y, ∃ z ∈ sees x B u, g z ≠ g y)
    {T : Finset (σ → Generic)} {P : Ideal (Forms σ)} {b : ℚ} {F : Slots71 → Forms σ}
    (h : Concentrated b T P) (hb : 146900*(s : ℚ) ≤ b)
    (hf : ∀ i, (F i).totalDegree ≤ width71 m n i)
    (hj : ∀ x₀ ∈ sites T P, ∃ z ∈ u, ∀ i, eval x₀ (F i) = coords71 x B G z i)
    (hr : ∀ z ∈ u, ∃ x₀ ∈ sites T P, ∀ i, eval x₀ (F i) = coords71 x B G z i)
    (hnz : ∀ z ∈ u, eval (x z) B ≠ 0)
    (U : Branch R L) (θ : L →+* E) (ρ : Generic →+* E) (ψ : Forms σ →+* E)
    (hψ : ∀ a, ψ (C a) = ρ a) (hP : ∀ p ∈ P, ψ p = 0)
    (M : Model U θ ρ (ψ (F none)) (fun l => ψ (F (slot71 l)))) : False := by
  let Q : Ideal (Forms Slots71) := P.comap (aeval (R:=Generic) F).toRingHom
  have hon (q : Forms Slots71) (hq : q ∈ Q) (z : K) (hz : z ∈ u) :
      eval (coords71 x B G z) q = 0 := by
    obtain ⟨x₀,hX,hX'⟩ := hr z hz
    rw [←mapped_eval hX',←aeval_eq_eval]
    exact (mem_filter.mp hX).2 _ hq
  obtain ⟨W,hW⟩ := h.mapped_weights (lt_of_lt_of_le (by positivity) hb) 262144 hf hj
  let φ : Forms Slots71 →+* E := ψ.comp (aeval (R:=Generic) F).toRingHom
  have hφ (a : Generic) : φ (C a) = ρ a := by
    change ψ (aeval F (C a)) = ρ a
    rw [aeval_C]
    exact hψ a
  have hX (l : Slots71) : φ (MvPolynomial.X l) = ψ (F l) := by
    change ψ (aeval F (MvPolynomial.X l)) = ψ (F l)
    rw [aeval_X]
  have hM : Model U θ ρ (φ (MvPolynomial.X none)) (fun l => φ (MvPolynomial.X (slot71 l))) := by
    simp only [hX]
    exact M
  apply inlet_distribution hg hd hfull hs (from_coordinates71 hc) hμ hm hn
    (WeightCap.var (w := width71 m n) none)
    (fun l _ => (WeightCap.var (w := width71 m n) _).mono (price_slot71 m n l))
    _ (slot71 0) (by exact (price_slot71 m n 0).trans (by simp)) _
    W (hb.trans_eq hW.symm) U θ ρ φ hφ (fun p hp => hP _ hp) hM
  · intro z hz
    rw [eval_X]
    exact hnz z hz
  · intro y he
    obtain ⟨z,hz,_⟩ := hv y
    have hz' := (mem_filter.mp hz).1
    obtain ⟨z',hz₁,hne⟩ := hv z
    have hz₂ := (mem_filter.mp hz₁).1
    have h0 := hon _ he _ hz'
    have h1 := hon _ he _ hz₂
    rw [map_sub,eval_X,eval_C,moves71 hc hz'] at h0
    rw [map_sub,eval_X,eval_C,moves71 hc hz₂] at h1
    exact hne (injGeneric ((sub_eq_zero.mp h1).trans (sub_eq_zero.mp h0).symm))
end Koala73.Slices.Orbit.Soundings
end
end
