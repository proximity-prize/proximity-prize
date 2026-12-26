import ProximityPrize.SubmissionLower.PoleCore
set_option linter.all false

/- Moved unchanged from the Estuary series at 39db4b51 to shorten the import path. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
/- ScaleAssignPins73 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
open UniqueFactorizationMonoid
variable {F : Type*} [Field F] {S T t : Finset F}
variable {U D : F[X]} {P Q : Post F} {z : F} {g : F → F[X]}
variable {m b d M E H w w' A : ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def poles (D : F[X]) := (normalizedFactors D).toFinset
def depth (D : F[X]) (p : F[X]) := (normalizedFactors D).count p
def side (P Q : Post F) (p : F[X]) := if p ∣ P.D then P else Q
theorem poles_sep (hD : D ≠ 0) (hc : IsCoprime D (nodes S)) :
    Separate S id (poles D) id := by
  have hx (p : F[X]) (hp : p ∈ poles D) : p ∈ normalizedFactors D := Multiset.mem_toFinset.mp hp
  refine ⟨Set.injOn_id _,fun p hp => prime_of_normalized_factor _ (hx p hp),?_,?_⟩
  · intro p hp q hq hne
    have hi := (mem_normalizedFactors_iff' hD).mp (hx p hp) |>.1
    have hj := (mem_normalizedFactors_iff' hD).mp (hx q hq) |>.1
    exact hi.coprime_iff_not_dvd.mpr (fun hd => hne
      (mem_normalizedFactors_eq_of_associated (hx p hp) (hx q hq)
        (hi.associated_of_dvd hj hd)))
  intro i hi p hp
  have hz : τ-C i ∣ nodes S := dvd_prod_of_mem (fun j => τ-C j) hi
  exact (hc.symm.of_isCoprime_of_dvd_left hz).of_isCoprime_of_dvd_right
    (dvd_of_mem_normalizedFactors (hx p hp))
theorem packed (hD : D ≠ 0) :
    Associated (∏ p ∈ poles D, p^depth D p) D := by
  rw [poles]
  unfold depth
  rw [← Finset.prod_multiset_count]
  exact prod_normalizedFactors hD
theorem depth_sum (hD : D ≠ 0) :
    ∑ p ∈ poles D, p.natDegree * depth D p = D.natDegree := by
  have h := (packed hD)
  have ht : (∏ p ∈ poles D, p^depth D p).natDegree = D.natDegree :=
    le_antisymm (natDegree_le_of_dvd h.dvd hD)
      (natDegree_le_of_dvd h.symm.dvd (h.ne_zero_iff.mpr hD))
  rw [natDegree_prod _ _ (prod_ne_zero_iff.mp (h.ne_zero_iff.mpr hD))] at ht
  simpa only [natDegree_pow,Nat.mul_comm] using ht
theorem depth_dvd {p : F[X]} (hD : D ≠ 0) (hp : p ∈ poles D) :
    p ^ depth D p ∣ D :=
  dvd_trans (dvd_prod_of_mem (fun j => j ^ depth D j) hp) (packed hD).dvd
theorem side_dvd (hP : P.D ≠ 0) (hQ : Q.D ≠ 0) (h : IsCoprime P.D Q.D)
    {p : F[X]} (hp : p ∈ poles (P.D*Q.D)) :
    p^depth (P.D*Q.D) p ∣ (side P Q p).D := by
  have ht := depth_dvd (mul_ne_zero hP hQ) hp
  have hx : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  unfold side
  split
  next hl => exact (h.of_isCoprime_of_dvd_left hl).pow_left.dvd_of_dvd_mul_right ht
  next hr => exact (hx.irreducible.coprime_iff_not_dvd.mpr hr).pow_left.dvd_of_dvd_mul_left ht
end Koala73.Polar.ScaleProfile
end
end

/- ScaleAssignPair73 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {S T t : Finset F}
variable {U D : F[X]} {P Q : Post F} {z : F} {g : F → F[X]}
variable {m b d M E H w w' A : ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def mass (P Q : Post F) (R : Tri) :=
  contactMass (poles (P.D*Q.D)) id (fun j => (side P Q j).α) (fun j => (side P Q j).β)
    (depth (P.D*Q.D)) R
variable {v : Source F M E (d+2*b) H}
end Koala73.Polar.ScaleProfile
end
end

/- PinRead71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
variable {F : Type*} [Field F] {s : Finset F} {q : ℕ}
local notation "τ" => (Polynomial.X : F[X])
def key (s : Finset F) (z : ℕ) (i : F) := (Lagrange.basis s id i).coeff z
theorem key_apply (hq : q < s.card) (z : ℕ) :
    (τ^q).coeff z = ∑ i ∈ s, i^q * key s z i := by
  have h : (τ^q).degree < s.card := degree_le_natDegree.trans_lt (by
    rw [natDegree_X_pow]
    exact_mod_cast hq)
  have e := congrArg (fun g : Polynomial F => g.coeff z)
    (Lagrange.eq_interpolate (v := id) (Set.injOn_id _) h)
  rw [Lagrange.interpolate_apply,finsetSum_coeff] at e
  simpa only [eval_pow,eval_X,coeff_C_mul,id_eq,key] using e
theorem decode_coeff (D : Polynomial (Polynomial F)) (hd : D.natDegree < s.card) (z : ℕ) :
    D.coeff z = ∑ i ∈ s, eval (C i) D * C (key s z i) := by
  simp_rw [eval_eq_sum_range' hd,sum_mul]
  rw [sum_comm]
  conv_lhs => rw [D.as_sum_range_C_mul_X_pow' hd,finsetSum_coeff]
  refine sum_congr rfl fun j hj => ?_
  rw [coeff_C_mul,coeff_X_pow]
  simp_rw [mul_assoc,← map_pow,← map_mul]
  rw [← mul_sum,← map_sum,← key_apply (mem_range.mp hj),coeff_X_pow]
  split <;> simp
theorem interpolate_dvd {D : Polynomial (Polynomial F)} {p : F[X]}
    (hd : D.natDegree < s.card)
    (h : ∀ b ∈ s, p ∣ eval (C b) D) (z : ℕ) : p ∣ D.coeff z := by
  rw [decode_coeff D hd]
  exact dvd_sum fun j hj => dvd_mul_of_dvd_left (h j hj) _
open ScaleProfile
variable {A B : Polynomial (Polynomial F)} {u : ℕ}
variable {P : Polynomial (Polynomial (Polynomial F))} {z : F} {f π : F[X]}
theorem pin_coeff (hn : π ≠ 0) (hi : IsCoprime π (A.map (evalRingHom z)))
    (hr : π^u ∣ A.map (evalRingHom z)*f-B.map (evalRingHom z))
    (hk : P.natDegree < s.card) (j : ℕ) :
    π^(ord (π.map C) B u (adjust A P)-j*u) ∣ (taylor f (specialize P z)).coeff j := by
  let D := (taylor f (specialize P z)).comp (C (π^u)*Polynomial.X)
  let v := ord (π.map C) B u (adjust A P)
  have hd : D.natDegree < s.card := by
    unfold D
    rw [natDegree_comp,natDegree_taylor,natDegree_C_mul (pow_ne_zero u hn),natDegree_X,mul_one]
    exact natDegree_map_le.trans_lt hk
  have h (c : F) (_ : c ∈ s) : π^v ∣ eval (C c) D := by
    unfold D
    rw [eval_comp,eval_mul,eval_C,eval_X,taylor_eval]
    apply pin_value hi
    rw [mul_add,add_sub_assoc]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hr
  have hh := interpolate_dvd hd h j
  unfold D at hh
  rw [comp_C_mul_X_coeff,← pow_mul,mul_comm u j] at hh
  change π^(v-j*u) ∣ _
  by_cases hj : j*u ≤ v
  · apply (mul_dvd_mul_iff_right (pow_ne_zero (j*u) hn)).mp
    rwa [← pow_add,Nat.sub_add_cancel hj]
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _
end Koala73.Polar.Pin71
end
end

/- PinDet71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
variable {A : Type*} [CommRing A] {P Q : A[X]} {π : A} {k v u : ℕ}
def rowStart (k v u : ℕ) (j : Fin (k+k)) : ℕ :=
  j.addCases (fun l : Fin k => v+l.val*u) (fun l : Fin k => v+l.val*u)
def rowLoss (k u : ℕ) (j : Fin (k+k)) : ℕ :=
  j.addCases (fun _ : Fin k => u) (fun _ : Fin k => 0)
def expRow (v u : ℕ) (σ : Equiv.Perm (Fin (k+k))) (j : Fin (k+k)) : ℕ :=
  rowStart k v u j - ((σ j).val*u + rowLoss k u j)
theorem signed_sum (v u : ℕ) (σ : Equiv.Perm (Fin (k+k))) :
    2*k*v-k*(k+1)*u ≤ ∑ j, expRow v u σ j := by
  have hh : ∑ j, rowStart k v u j ≤
      ∑ j, (expRow v u σ j + ((σ j).val*u + rowLoss k u j)) :=
    sum_le_sum fun _ _ => by unfold expRow; omega
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun j => j.val*u),
    Fin.sum_univ_add (fun j : Fin (k+k) => j.val*u),
    Fin.sum_univ_add (rowStart k v u),Fin.sum_univ_add (rowLoss k u)] at hh
  simp only [rowStart,rowLoss,Fin.addCases_left,Fin.addCases_right,Fin.val_natAdd,
    Fin.val_castAdd,Nat.add_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at hh
  apply Nat.sub_le_iff_le_add.mpr
  linarith only [hh]
theorem entry_power
    (hp : ∀ i, π^(v-i*u) ∣ P.coeff i)
    (hq : ∀ i, π^(v-u-i*u) ∣ Q.coeff i)
    (σ : Equiv.Perm (Fin (k+k))) (j : Fin (k+k)) :
    π^(expRow v u σ j) ∣ P.sylvester Q k k (σ j) j := by
  induction j using Fin.addCases with
  | left l =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,
      expRow,rowStart,rowLoss]
    split
    next h =>
      refine dvd_trans (pow_dvd_pow π ?_) (hq _)
      have := Nat.mul_le_mul_right u h.1
      rw [Nat.sub_mul]
      omega
    exact dvd_zero _
  | right l =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,
      expRow,rowStart,rowLoss]
    split
    next h =>
      refine dvd_trans (pow_dvd_pow π ?_) (hp _)
      have := Nat.mul_le_mul_right u h.1
      rw [Nat.sub_mul]
      omega
    exact dvd_zero _
theorem weighted_resultant
    (hp : ∀ i, π^(v-i*u) ∣ P.coeff i)
    (hq : ∀ i, π^(v-u-i*u) ∣ Q.coeff i) (k : ℕ) :
    π^(2*k*v-k*(k+1)*u) ∣ resultant P Q k k := by
  rw [resultant,Matrix.det_apply]
  apply dvd_sum
  intro σ _
  have hd : ∏ j, π^(expRow v u σ j) ∣ ∏ j, P.sylvester Q k k (σ j) j :=
    prod_dvd_prod_of_dvd _ _ fun j _ => entry_power hp hq σ j
  rw [prod_pow_eq_pow_sum] at hd
  have hu := (pow_dvd_pow π (signed_sum v u σ)).trans hd
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh | hh <;> simpa [hh] using hu
end Koala73.Polar.Pin71
end
end

/- PinSeed71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard
variable {A : Type*} [CommRing A] {π U l : A[X]} {y : A[X]}
    {q : Polynomial (Polynomial A)} {t m u : ℕ}
theorem translated (q : Polynomial (Polynomial A)) (y : A[X]) :
    byCoeff (speed A) (taylor y q) =
      taylor y (byCoeff (speed A) q) + taylor y (derivative q) * C (speed A y) := by
  let : Differential A[X] := ⟨speed A⟩
  have hc (b : A[X]) : byCoeff (speed A) (C b) = C (speed A b) :=
    Differential.mapCoeffs_C b
  have hx : byCoeff (speed A) Polynomial.X = 0 := Differential.mapCoeffs_X
  have he := rule (e := byCoeff (speed A)) (d := speed A) hc q (Polynomial.X+C y)
  rw [map_add,hx,hc,zero_add] at he
  simp only [taylor_apply]
  simpa only [algebraMap_eq,eval_map,comp] using he
theorem y_contact (hp : ∀ i, π^(t-i*u) ∣ (taylor y q).coeff i) (j : ℕ) :
    π^(t-u-j*u) ∣ (taylor y (derivative q)).coeff j := by
  have he : taylor y (derivative q) = derivative (taylor y q) := by
    rw [taylor_apply,taylor_apply,Polynomial.derivative_comp,derivative_add,derivative_X,
      derivative_C,add_zero,one_mul]
  rw [he,coeff_derivative]
  refine dvd_mul_of_dvd_left ((pow_dvd_pow π ?_).trans (hp (j+1))) _
  rw [Nat.succ_mul]
  omega
theorem x_contact (hu : 0 < u) (hp : ∀ i, π^(t-i*u) ∣ (taylor y q).coeff i) (j : ℕ) :
    π^(t-u-j*u) ∣ (taylor y (byCoeff (speed A) q)).coeff j := by
  rw [eq_sub_iff_add_eq.mpr (translated q y).symm,coeff_sub,byCoeff_at,speed_eq,coeff_mul_C]
  exact dvd_sub ((pow_dvd_pow π (by omega : t-u-j*u ≤ t-j*u-1)).trans
    (pow_sub_one_dvd_derivative_of_pow_dvd (hp j))) (dvd_mul_of_dvd_left (y_contact hp j) _)
theorem restore (hp : ∀ i, π^(t-i*u) ∣ (taylor y q).coeff i) (j : ℕ) :
    π^(t-j*u) ∣ (taylor y (C l*q)).coeff j := by
  rw [taylor_mul,taylor_C,coeff_C_mul]
  exact dvd_mul_of_dvd_right (hp j) _
theorem target (hp : ∀ i, π^(t-i*u) ∣ (taylor y q).coeff i)
    (j : ℕ) : π^(t-j*u) ∣ (taylor y ((Polynomial.X-C U)*q)).coeff j := by
  rw [taylor_mul,map_sub,taylor_X,taylor_C,add_sub_assoc,←map_sub,add_mul,coeff_add]
  apply dvd_add
  · cases j with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul]
      refine (pow_dvd_pow π ?_).trans (hp j)
      rw [Nat.succ_mul]
      omega
  rw [coeff_C_mul]
  exact dvd_mul_of_dvd_right (hp j) _
theorem lifted {B : Type*} [CommRing B] {p : B[X]} {v b : B} (j : ℕ)
    (hp : b^(t-j*u) ∣ (taylor v p).coeff j) :
    (C b)^(t-j*u) ∣ (taylor (C v) (p.map C)).coeff j := by
  rw [← map_taylor,coeff_map,← map_pow]
  exact map_dvd C hp
theorem rows {B : Type*} [CommRing B] {a b c : B[X]} {r v : B}
    (ha : ∀ i, r^(t-i*u) ∣ (taylor v a).coeff i)
    (hb : ∀ i, r^(t-i*u) ∣ (taylor v b).coeff i)
    (hc : ∀ i, r^(t-i*u) ∣ (taylor v c).coeff i) (j : ℕ) :
    (C r)^(t-j*u) ∣ (taylor (C v) (cubic a b c 0)).coeff j := by
  simp only [cubic,Polynomial.map_zero,zero_mul,add_zero,map_add,taylor_mul,taylor_C,
    coeff_add,coeff_mul_C]
  exact dvd_add (dvd_add (lifted j (ha j)) (dvd_mul_of_dvd_left (lifted j (hb j)) _))
    (dvd_mul_of_dvd_left (lifted j (hc j)) _)
theorem local_charge [IsDomain A] (he : q.natDegree = m) (hm : 0 < m) (hu : 0 < u)
    (hp : ∀ i, π^(t-i*u) ∣ (taylor y q).coeff i) :
    C (π^(2*m*t-m*(m+1)*u)) ∣ seed m l U q := by
  have hd := natDegree_derivative_le q
  rw [he] at hd
  have he' := (natDegree_map_eq_of_injective C_injective q).trans he
  have hc : (cubic ((Polynomial.X-C U)*derivative q) (C l*byCoeff (speed A) q)
      (C l*derivative q) 0).natDegree ≤ m := by
    apply cubic_le
    · apply natDegree_mul_le.trans
      rw [natDegree_X_sub_C]
      omega
    · exact (natDegree_C_mul_le ..).trans ((byCoeff_le _ _).trans_eq he)
    · exact (natDegree_C_mul_le ..).trans (hd.trans (Nat.sub_le ..))
    simp
  rw [seed,probe,output,← Tangent.shift he' hc (C y),map_pow]
  exact weighted_resultant (fun j => lifted j (hp j))
    (rows (target (y_contact hp)) (restore (x_contact hu hp)) (restore (y_contact hp))) m
end Koala73.Polar.Pin71
end
end

/- PinWarp71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial ScaleBoard
open scoped Polynomial Classical
variable {F : Type*} [Field F] {q : Polynomial (Polynomial F)} {c : F}
    {E d s : ℕ} {f π τ : F[X]}
theorem warp_dvd_power (hn : π ≠ 0) (hf : f.natDegree ≤ E) (hh : π^s ∣ f) :
    (warp π.natDegree c π)^s ∣ warp E c f := by
  by_cases hz : f = 0
  · rw [hz, warp_zero]
    exact dvd_zero _
  obtain ⟨g,hg⟩ := hh
  have hgn : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hz)
  rw [hg,natDegree_mul (pow_ne_zero s hn) hgn,natDegree_pow] at hf
  have hx := warp_mul (c:=c) (f:=π^s) (E:=s*π.natDegree)
    (by rw [natDegree_pow]) (show g.natDegree ≤ E-s*π.natDegree by omega)
  rw [Nat.add_sub_of_le (by omega : s*π.natDegree ≤ E),warp_pow le_rfl] at hx
  rw [hg,hx]
  exact dvd_mul_right _ _
theorem warp_contact (hn : π ≠ 0) (hq : Fit q E d) (hf : f.natDegree ≤ d)
    (i : ℕ) (hh : π^s ∣ (taylor f q).coeff i) :
    (warp π.natDegree c π)^s ∣ (taylor (warp d c f) (shift E d c q)).coeff i := by
  rw [shift_taylor hq i hf]
  apply warp_dvd_power hn _ hh
  rw [taylor_coeff]
  exact (fit_hasse hq i).eval_le hf
theorem warp_top (hc : eval c π ≠ 0) :
    (warp π.natDegree c π).natDegree = π.natDegree := by
  refine le_antisymm (warp_deg le_rfl) ?_
  apply le_natDegree_of_ne_zero
  rwa [warp_lead]
theorem warp_origin (hπ : π ≠ 0) (c : F) :
    IsCoprime (warp π.natDegree c π) (Polynomial.X : F[X]) := by
  apply IsCoprime.symm
  apply prime_X.coprime_iff_not_dvd.mpr
  rw [ X_dvd_iff,warp,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero]
  have hn : taylor c π ≠ 0 := fun hz => hπ (taylor_injective c (hz.trans (map_zero _).symm))
  have ha := leadingCoeff_ne_zero.mpr hn
  rwa [leadingCoeff,natDegree_taylor] at ha
theorem warp_sep (hπ : π ≠ 0) (hτ : τ ≠ 0) (hh : IsCoprime π τ) (c : F) :
    IsCoprime (warp π.natDegree c π) (warp τ.natDegree c τ) := by
  obtain ⟨a,b,he⟩ := hh
  let N := max (a*π).natDegree (b*τ).natDegree
  have hn : IsCoprime (warp π.natDegree c π) (warp N c 1) := by
    rw [show warp N c 1 = Polynomial.X ^ N by rw [warp, taylor_one, map_one, reflect_one]]
    exact (warp_origin hπ c).pow_right
  have h₁ : warp π.natDegree c π ∣ warp N c (a*π) := by
    simpa only [pow_one] using warp_dvd_power (s:=1) (c:=c) (E:=N) (f:=a*π) hπ
      (le_max_left _ _) (by rw [pow_one]; exact dvd_mul_left _ _)
  have h₂ : warp τ.natDegree c τ ∣ warp N c (b*τ) := by
    simpa only [pow_one] using warp_dvd_power (s:=1) (c:=c) (E:=N) (f:=b*τ) hτ
      (le_max_right _ _) (by rw [pow_one]; exact dvd_mul_left _ _)
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  rw [← he,warp_add,hu,hv] at hn
  exact hn.of_mul_add_left_right.of_mul_right_left
end Koala73.Polar.Pin71
end
end

/- PinLift71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H M A k : ℕ} {s S t : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f g : F → F[X]} {c : F}
    {P Q : Post F} {w w' : ℕ}
theorem swap_eval (R : Polynomial (Polynomial F)) (z : F) :
    eval (C z) (Bivariate.swap R) = R.map (evalRingHom z) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,eval_add,hp,hq,Polynomial.map_add]
  | monomial n p =>
    rw [Bivariate.swap_monomial,eval_mul,eval_C,eval_map,map_monomial,coe_evalRingHom]
    simp [eval₂_at_apply,← C_mul_X_pow_eq_monomial]
theorem fixed_polynomial {R : Polynomial (Polynomial F)} {D : F[X]}
    (hh : narrow R H) (hs : H < s.card) (hd : ∀ z ∈ s, D ∣ R.map (evalRingHom z)) :
    D.map C ∣ R := by
  suffices h : Bivariate.swap (D.map C) ∣ Bivariate.swap R by
    obtain ⟨G,hG⟩ := h
    exact ⟨Bivariate.swap.symm G,Bivariate.swap.injective (by rw [map_mul,
      AlgEquiv.apply_symm_apply,hG])⟩
  rw [Bivariate.swap_map_C,C_dvd_iff_dvd_coeff]
  apply interpolate_dvd ((axis_bound.mpr hh).trans_lt hs)
  simpa only [swap_eval] using hd
theorem content_of_specialization {π : F[X]}
    (he : q.natDegree = k) (hk : 0 < k)
    (hh : ∀ i, narrow (q.coeff i) H) (hs : (2*k+1)*H < t.card)
    (hd : ∀ z ∈ t, (specialize q z).natDegree = k →
      C π ∣ seed k (nodes S) U (specialize q z)) :
    π.map C ∣ (board k S U q).content := by
  let s := t.filter fun z => ¬ (q.coeff k).map (evalRingHom z) = 0
  have hkn : q.coeff k ≠ 0 := by
    rw [← he,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr fun h => hk.ne (by rwa [h,natDegree_zero] at he)
  have hcard : 2*k*H < s.card := by
    have hf := (hh k).few hkn t
    have hc := card_filter_add_card_filter_not (s:=t)
      (fun z => (q.coeff k).map (evalRingHom z) = 0)
    rw [add_mul,one_mul] at hs
    unfold s
    omega
  have hz : ∀ i, narrow ((board k S U q).coeff i) (2*k*H) :=
    seed_height (m:=k) (Size.deg F) (constant_height (nodes S)) (constant_height U) hh
  apply dvd_content_iff_C_dvd.mpr
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply fixed_polynomial (hz i) hcard
  intro z hz'
  obtain ⟨ht,hn⟩ := mem_filter.mp hz'
  have hkn' : (specialize q z).natDegree = k := by
    apply le_antisymm (natDegree_map_le.trans_eq he)
    apply le_natDegree_of_ne_zero
    rw [coeff_map]
    exact hn
  have h : C π ∣ specialize (board k S U q) z := by
    rw [read_board,← seed_eq]
    exact hd z ht hkn'
  have hi := (C_dvd_iff_dvd_coeff _ _).mp h i
  rw [specialize,coeff_map] at hi
  exact hi
end Koala73.Polar.Pin71
end
end

/- PinBoard71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H M A k : ℕ} {s S t : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f g : F → F[X]} {c : F}
    {P Q : Post F} {w w' : ℕ}
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def exponent (P Q : Post F) (q : Tri) (k : ℕ) (j : F[X]) :=
  2*k*ord (j.map C) (side P Q j).β (depth (P.D*Q.D) j) (adjust (side P Q j).α q)
    - k*(k+1)*depth (P.D*Q.D) j
theorem at_pole {S' : Finset F} {U' j : F[X]}
    (hp : Works P w S t g) (hq : Works Q w' S t g) (hc : IsCoprime P.D Q.D)
    (hg : ∀ z ∈ t, (g z).natDegree ≤ d)
    (he : q.natDegree = k) (hk : 0 < k) (ht : k < t.card)
    (hfit : Fit q E d) (hh : ∀ i, narrow ((shift E d (C c) q).coeff i) H)
    (hs : (2*k+1)*H < t.card) (hj : j ∈ poles (P.D*Q.D)) :
    ((warp j.natDegree c j).map C)^(exponent P Q q k j) ∣
      (board k S' U' (shift E d (C c) q)).content := by
  let u := depth (P.D*Q.D) j
  have hu : 0 < u := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hj)
  have hj' := side_dvd hp.nonzero hq.nonzero hc hj
  have hj'' : j ∣ (side P Q j).D := (dvd_pow_self _ hu.ne').trans hj'
  have hjn : j ≠ 0 := ((poles_sep (mul_ne_zero hp.nonzero hq.nonzero)
      (hp.free.mul_left hq.free)).prime j hj).ne_zero
  have hsides : ∃ w, Works (side P Q j) w S t g := by
    unfold side
    split
    · exact ⟨_,hp⟩
    exact ⟨_,hq⟩
  obtain ⟨w,hw⟩ := hsides
  rw [← Polynomial.map_pow]
  apply content_of_specialization (shift_deg.trans he) hk hh hs
  intro z hz hdeg
  apply local_charge (y:=warp d c (g z)) hdeg hk hu
  intro i
  rw [specialize,shift_map,coe_evalRingHom,eval_C]
  apply warp_contact hjn (hfit.mapping (evalRingHom z)) (hg z hz)
  exact pin_coeff hjn ((hw.clean z hz).of_isCoprime_of_dvd_left hj'')
    (hj'.trans (hw.residue z hz)) (he.trans_lt ht) i
end Koala73.Polar.Pin71
end
end

/- PinDegree71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset
open Polynomial ScaleProfile
open scoped Polynomial Classical
variable {F : Type*} [Field F] {S : Finset F} {c : F} {J : Finset F[X]}
  {t : F → ℕ} {p : F[X] → ℕ} {G : Polynomial (Polynomial F)}
local notation "τ" => (Polynomial.X : F[X])
theorem warp_cross {i : F} {j : F[X]} (hi : i ≠ c)
    (h : IsCoprime (τ-C i) j) :
    IsCoprime (τ-C ((i-c)⁻¹)) (warp j.natDegree c j) := by
  apply (prime_X_sub_C _).coprime_iff_not_dvd.mpr
  intro hd
  have hz : eval ((i-c)⁻¹) (warp j.natDegree c j) = 0 := dvd_iff_isRoot.mp hd
  apply (prime_X_sub_C _).coprime_iff_not_dvd.mp h
  apply dvd_iff_isRoot.mpr
  change eval i j = 0
  rw [← warp_at le_rfl hi,hz,zero_mul]
theorem warp_polynomial {g : F[X]} (h : Separate S id J id) (hc : c ∉ S)
    (hv : ∀ j ∈ J, eval c j ≠ 0) (hg : g ≠ 0)
    (hs : ∀ i ∈ S, (τ-C ((i-c)⁻¹))^(t i) ∣ g)
    (hp : ∀ j ∈ J, (warp j.natDegree c j)^(p j) ∣ g) :
    (∑ i ∈ S, t i) + ∑ j ∈ J, j.natDegree * p j ≤ g.natDegree := by
  have hl : IsCoprime (∏ i ∈ S, (τ-C ((i-c)⁻¹))^(t i))
      (∏ j ∈ J, (warp j.natDegree c j)^(p j)) :=
    IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j hj =>
      (warp_cross (i:=i) (c:=c) (j:=j) (fun e => hc (e ▸ hi)) (h.cross i hi j hj)).pow
  have hx : (∏ i ∈ S, (τ-C ((i-c)⁻¹))^(t i)) ∣ g := by
    refine Finset.prod_dvd_of_coprime ?_ hs
    intro i _ k _ hne
    have hij : (i-c)⁻¹ ≠ (k-c)⁻¹ := fun he =>
      hne (sub_left_injective (inv_injective he))
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
  have hy : (∏ j ∈ J, (warp j.natDegree c j)^(p j)) ∣ g :=
    Finset.prod_dvd_of_coprime (fun i hi j hj hn =>
      (warp_sep (h.prime i hi).ne_zero (h.prime j hj).ne_zero (h.pair i hi j hj hn) c).pow) hp
  have hu := natDegree_le_of_dvd (hl.mul_dvd hx hy) hg
  have hs' (i) (_ : i ∈ S) := pow_ne_zero (t i) (X_sub_C_ne_zero ((i-c)⁻¹))
  have hp' (j) (hj : j ∈ J) : (warp j.natDegree c j)^(p j) ≠ 0 :=
    pow_ne_zero _ (fun he => (h.prime j hj).ne_zero
      (warp_inj _ _ (he.trans (warp_zero c j.natDegree).symm)))
  rw [natDegree_mul (prod_ne_zero_iff.mpr hs') (prod_ne_zero_iff.mpr hp'),
    natDegree_prod _ _ hs',natDegree_prod _ _ hp'] at hu
  refine le_trans ?_ hu
  apply Nat.add_le_add
  · exact sum_le_sum (fun i _ => by rw [natDegree_pow,natDegree_X_sub_C,mul_one])
  exact sum_le_sum (fun j hj => by rw [natDegree_pow,warp_top (hv j hj),mul_comm])
theorem warp_degree (h : Separate S id J id) (hc : c ∉ S)
    (hv : ∀ j ∈ J, eval c j ≠ 0) (hg : G ≠ 0)
    (hs : ∀ i ∈ S, (Polynomial.X-C (C ((i-c)⁻¹)))^(t i) ∣ G)
    (hp : ∀ j ∈ J, ((warp j.natDegree c j).map C)^(p j) ∣ G) :
    (∑ i ∈ S, t i) + ∑ j ∈ J, j.natDegree * p j ≤ G.natDegree := by
  let a := (Bivariate.swap G).natDegree
  have hn : (Bivariate.swap G).coeff a ≠ 0 := by
    rw [show a = _ from rfl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hg)
  have hh : ((Bivariate.swap G).coeff a).natDegree ≤ G.natDegree := by
    apply (axis_bound (q:=Bivariate.swap G)).mp
    exact le_of_eq (congrArg natDegree (Bivariate.swap.symm_apply_apply G))
  apply le_trans _ hh
  refine warp_polynomial h hc hv hn ?_ (fun j hj => lift_column (hp j hj) a)
  intro i hi
  apply lift_column
  rw [Polynomial.map_sub,map_X,map_C]
  exact hs i hi
end Koala73.Polar.Pin71
end
end

/- PinCharge71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H M A k : ℕ} {s S t : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f g : F → F[X]} {c : F}
    {P Q : Post F} {w w' : ℕ}
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def charge (S : Finset F) (U : F[X]) (P Q : Post F) (q : Tri) (k : ℕ) :=
  (∑ x ∈ S, ScaleBoard.contact q x (U.eval x)^2) +
    ∑ j ∈ poles (P.D*Q.D), j.natDegree * exponent P Q q k j
theorem charge_mass (hp : P.D ≠ 0) (hq : Q.D ≠ 0) (he : Q.D.natDegree = P.D.natDegree) :
    (∑ x ∈ S, ScaleBoard.contact q x (U.eval x)^2) + 2*k*ScaleProfile.mass P Q q ≤
      charge S U P Q q k + 2*P.D.natDegree*k*(k+1) := by
  have hd := depth_sum (mul_ne_zero hp hq)
  rw [natDegree_mul hp hq,he,← two_mul] at hd
  rw [charge, add_assoc,← hd,ScaleProfile.mass,contactMass,mul_sum,sum_mul,sum_mul,← sum_add_distrib]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j hj
  simp only [id_eq]
  rw [mul_left_comm (2*k),mul_assoc j.natDegree _ k,mul_assoc j.natDegree _ (k+1),← mul_add]
  apply Nat.mul_le_mul_left
  rw [exponent, mul_assoc (depth (P.D * Q.D) j), mul_comm (depth (P.D * Q.D) j)]
  omega
theorem charge_move {S' : Finset F} {U' : F[X]}
    (hp : Works P w S t g) (hq : Works Q w' S t g) (hcop : IsCoprime P.D Q.D)
    (hg : ∀ z ∈ t, (g z).natDegree ≤ d)
    (hh : ∀ i, narrow ((shift E d (C c) q).coeff i) H)
    (hroom : (2*k+1)*H < t.card) (ht : k < t.card)
    (hv : eval c (P.D*Q.D) ≠ 0)
    (hc : c ∉ S) (he : q.natDegree = k) (hm : 0 < k)
    (hx : Fit q E d) (hprim : q.IsPrimitive)
    (hs : ∀ x ∈ S, (x-c)⁻¹ ∈ S') (hu : ∀ x ∈ S, U'.eval ((x-c)⁻¹) = U.eval x / (x-c)^d)
    (hn : board k S' U' (shift E d (C c) q) ≠ 0) :
    charge S U P Q q k ≤ (board k S' U' (shift E d (C c) q)).content.natDegree := by
  have hq' : q ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at he
    exact hm.ne he
  have hgood (j : F[X]) (hj : j ∈ poles (P.D*Q.D)) : eval c j ≠ 0 := by
    obtain ⟨r,hr⟩ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
      (Multiset.mem_toFinset.mp hj)
    rw [hr,eval_mul] at hv
    exact left_ne_zero_of_mul hv
  unfold charge
  apply warp_degree (t:=fun i=>ScaleBoard.contact q i (U.eval i)^2) (p:=exponent P Q q k) (poles_sep (mul_ne_zero hp.nonzero hq.nonzero) (hp.free.mul_left hq.free))
    hc hgood (mt content_eq_zero_iff.mp hn)
  · intro x h
    refine at_site (shift_deg.trans he) hm ?_ (hs x h) (hu x h) ?_
    · simpa only [ScaleBoard.contact,he,mul_one] using
        ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
    intro j
    have hs' := contact_shift (y:=U.eval x) (show x ≠ c by intro h'; exact hc (h' ▸ h)) hx hq'
    apply dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_right hs' j))
    simpa only [ScaleBoard.contact,mul_one] using
      ord_coeff (P:=shift E d (C c) q) (u:=1) (y:=C (C (U.eval x / (x-c)^d)))
        (prime_X_sub_C (C ((x-c)⁻¹))) j
  exact fun j hj => at_pole hp hq hcop hg he hm ht hx hh hroom hj
end Koala73.Polar.Pin71
end
end
/- PinFlat71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H M A k : ℕ} {s S t : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f g : F → F[X]} {c : F}
    {P Q : Post F} {w w' : ℕ}
variable [Fintype F] [CharP F p]
theorem contact_flat (h₁ : Works P w S t g) (h₂ : Works Q w' S t g)
    (hcop : IsCoprime P.D Q.D) (hdeg : Q.D.natDegree = P.D.natDegree)
    (hg : ∀ z ∈ t, (g z).natDegree ≤ d) (hroom : (2*m+1)*H < t.card) (ht' : m < t.card)
    (hc : ScaleCap F p M n E e d) (hn : S.card ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (he : q.natDegree = m) (hm : 0 < m) (hM : m ≤ M)
    (hx : Fit q E d) (hz : ∀ i, narrow (q.coeff i) H)
    (hy : resultant q (derivative q) m m ≠ 0) (hb : resultant q (fleck q) m m ≠ 0)
    (hcard : n + 2*P.D.natDegree + 4*M*E + s.card*E < Fintype.card F) (hprim : q.IsPrimitive) :
    s.card*(A-d) ≤ priceTag M (e - charge S U P Q q m) (A-d)*H := by
  let R := resultant q (derivative q) m m * resultant q (fleck q) m m
  have hR : R.natDegree ≤ 4*M*E := by
    let v := Size.deg F[X]
    have hq : v.lift.ok q E := hx.limit
    have h₁ := v.res m m hq (v.der_ok hq)
    have h₂ := v.res m m hq (show v.lift.ok (fleck q) E from hx.fleck_ok.limit)
    apply le_trans (v.mul h₁ h₂)
    rw [show m*E+m*E+(m*E+m*E) = 4*m*E by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
  have hw (z : F) (hz : z ∈ s) : (slope q f z).natDegree ≤ E := by
    have hk : Fit (specialize q z) E d := hx.mapping (evalRingHom z)
    exact (hk.dy.eval_le (ht.deg z hz)).trans (Nat.sub_le _ _)
  let D := P.D*Q.D
  have hD : D ≠ 0 := mul_ne_zero h₁.nonzero h₂.nonzero
  have hd : D.roots.toFinset.card ≤ 2*P.D.natDegree := by
    apply Multiset.toFinset_card_le _ |>.trans
    apply (card_roots' _).trans
    rw [show D = P.D*Q.D from rfl, natDegree_mul h₁.nonzero h₂.nonzero,hdeg,two_mul]
  have hsize := (card_union_le S D.roots.toFinset).trans (Nat.add_le_add hn hd)
  obtain ⟨c,hbad,hc₁,hc₂⟩ := choose_point R (s:=s) (slope q f) (mul_ne_zero hy hb)
    hR hw (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hsize _) _) hcard)
  have hcs : c ∉ S := fun h => hbad (mem_union_left _ h)
  have hcd : eval c (P.D*Q.D) ≠ 0 := fun h => hbad (mem_union_right _
    (Multiset.mem_toFinset.mpr ((mem_roots hD).mpr h)))
  obtain ⟨S',U',hS',hU',hs',hu',htm⟩ := move_exact ht hcs
  have hp : (speed F) (C c) = 0 := by rw [speed_eq,derivative_C]
  have hv := hx.shifting (C c)
  have hz' : ∀ i, narrow ((shift E d (C c) q).coeff i) H :=
    (Size.deg F).shift_ok (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
  dsimp only [R] at hc₁
  rw [eval_mul] at hc₁
  refine ScaleBoard.bill hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
    (shift_deg.trans he) hm hM hv hz' ?_ ?_
    (make_top hx (hm.trans_eq he.symm) hr ht.deg hc₂) (charge_move h₁ h₂ hcop hg hz' hroom ht'
      hcd hcs he hm hx hprim hs' hu')
  · intro h
    apply (left_ne_zero_of_mul hc₁)
    rw [← shift_sep (c:=C c) hx,h,eval_zero]
  intro h
  apply (right_ne_zero_of_mul hc₁)
  rw [fleck,← shift_check hx hp]
  rw [fleck] at h
  rw [h,eval_zero]
end Koala73.Polar.Pin71
end
end

/- PinCost71 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
noncomputable section
namespace Koala73.Polar.Pin71
open Finset
theorem effective {ι : Type*} {S : Finset ι} (v : ι → ℕ) {k j W A d b m P «Z» : ℕ}
    (hl : ∀ x ∈ S, v x ≤ k)
    (hc : W + j*(d-2*b) + (∑ x ∈ S, (m-j-v x)) ≤ m*A + P)
    (hd : 2*b ≤ d) (he : j*(d-2*b) ≤ m*A)
    (hz : (∑ x ∈ S, v x ^ 2) + 2*k*P ≤ «Z» + 2*b*k*(k+1)) :
    k*(S.card+W)+k*W-k*k*d-«Z» ≤
      k*S.card + 2*b*k + 2*k*(m*A-j*(d-2*b)) - k*k*(d-2*b) - S.card*Quota71.loss k (m-j) := by
  have hv := sum_le_sum (s:=S) (fun x hx => ScaleBoard.site_floor (a:=m-j) (hl x hx))
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← Finset.mul_sum] at hv
  have hw : W + (∑ x ∈ S, (m-j-v x)) ≤ m*A-j*(d-2*b)+P := by omega
  have hh := Nat.mul_le_mul_left (2*k) hw
  rw [Nat.mul_add, Nat.mul_add (2*k) _ P] at hh
  have hcost : k*k*d = k*k*(d-2*b) + 2*b*k*k := by
    rw [show 2*b*k*k = k*k*(2*b) by ring, ← Nat.mul_add, Nat.sub_add_cancel hd]
  rw [Nat.mul_add _ k 1, Nat.mul_one] at hz
  rw [show k * (S.card + W) + k*W = k*S.card + 2*k*W by ring, Quota71.loss]
  omega
end Koala73.Polar.Pin71
end
end

/- PinQuotaTable71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset
def Quota (M m n b A d₀ q : ℕ) : Prop :=
  ∀ k j : ℕ, 1 ≤ k → k+j ≤ M →
    k*(k*n + 2*b*k + 2*k*(m*A-j*d₀) - k*k*d₀ - n*Quota71.loss k (m-j)) ≤ q
structure Profile (p N L n b A d m M E H e q : ℕ) : Prop where
  available : fastSpace M E d H n m b M 1 b p
  adequate : E ≤ m*A+(M*b+M*b)
  live : 0 < E
  degree : M < p
  bound : 2*M*d ≤ n+2*E
  expression : M*(n+E)+M*E ≤ e+M*M*d
  char : e < p
  field : e*(2*M) < N
  sites : n+2*b+4*M*E+L*E < N
  quota : Quota M m n b A (d-2*b) q
  flat : M*e ≤ p*q
  tight : (4*q+(4*M+1)*(A-d))*H + M*(A-d) < L*(A-d)
  base : 2*b ≤ d
  low : M*(d-2*b) ≤ m*A
  room : (2*M+1)*H < L
def scan (u q : ℕ) : Bool :=
  (List.range 42).all fun k => (List.range (42-k)).all fun j =>
    decide (k*(k*262144 + 2*u*k + 2*k*(28*178469-j*(131071-u))
      - k*k*(131071-u) - 262144*Quota71.loss k (28-j)) ≤ q)
theorem of_scan {u q : ℕ} (h : scan u q = true) :
    Quota 41 28 262144 u 178469 (131071-u) q := by
  intro k j _ hkj
  have h₁ := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem first : Quota 41 28 262144 11306 178469 (131071-11306) 1375361469 :=
  of_scan (by decide +kernel)
theorem middle : Quota 41 28 262144 11317 178469 (131071-11317) 1375921732 :=
  of_scan (by decide +kernel)
theorem last : Quota 41 28 262144 11497 178469 (131071-11497) 1385089672 :=
  of_scan (by decide +kernel)
theorem below {u q b a : ℕ} (hu : b+a ≤ u)
    (hc : Quota 41 28 262144 u 178469 (131071-u) q) :
    Quota 41 28 262144 b 178469 (131071+b-a-2*b) q := by
  have hb : b ≤ u := by omega
  have hd : 131071-u ≤ 131071+b-a-2*b := by omega
  intro k j hk hkj
  refine le_trans ?_ (hc k j hk hkj)
  apply Nat.mul_le_mul_left
  have h₁ := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
  have h₂ := Nat.mul_le_mul_left (2*k)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (28*178469))
  have h₃ := Nat.mul_le_mul_left (k*k) hd
  omega
end Koala73.Polar.Pin71
end
end

/- PinPrime71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H M A k : ℕ} {s S t : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f g : F → F[X]} {c : F}
    {P Q : Post F} {w w' : ℕ}
variable {B : ℕ} {r : Polynomial (Polynomial (Polynomial F))}
variable [Fintype F] [CharP F p] [Fact p.Prime]
theorem fee_prime (h : Profile p (Fintype.card F) t.card S.card P.D.natDegree A d m M E H e B)
    (h₁ : Works P w S t g) (h₂ : Works Q w' S t g)
    (hcop : IsCoprime P.D Q.D) (hdeg : Q.D.natDegree = P.D.natDegree)
    (hg : ∀ z ∈ t, (g z).natDegree ≤ d)
    (hn : q*r ≠ 0) (hm : (q*r).natDegree ≤ M) (hw : Fit (q*r) E d) (hh : highZ (q*r) ≤ H)
    (ho : ScaleProfile.grade d q + r.natDegree*(d-2*P.D.natDegree) +
          (∑ x ∈ S, (m-r.natDegree-ScaleBoard.contact q x (U.eval x))) ≤
            m*A + ScaleProfile.mass P Q q)
    (hi : Irreducible q) (hy : 0 < q.natDegree) (hz : 0 < highZ q) :
    Fee A d (tollRate M B (A-d)) t.card S U q := by
  have hc : ScaleCap F p M S.card E e d :=
    ⟨h.degree,h.bound,h.expression,h.char,h.field⟩
  rw [natDegree_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hm
  rw [highZ_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hh
  have hk : q.natDegree ≤ M := by omega
  intro s f ht hr hL
  by_cases hflat : fleck q = 0
  · have hs : S.card+4*M*E+t.card*E < Fintype.card F := by have := h.sites; omega
    exact fee_fleck hc le_rfl hs h.flat hi.ne_zero hk (hw.factor hn (dvd_mul_right _ _))
      hz hflat ht hr hL
  let W := ScaleProfile.grade d q
  have hfit := grade_fit d q
  have hw' : W ≤ E := weight_iff.mp (hw.factor hn (dvd_mul_right _ _))
  have hd : q.natDegree*d ≤ W :=
    (Nat.le_add_left _ _).trans (hfit _ (mt leadingCoeff_eq_zero.mp hi.ne_zero))
  have hp := cap_factor hc hw' hk hd
  have hprim := hi.isPrimitive hy.ne'
  let v := fun x => ScaleBoard.contact q x (U.eval x)
  have hl (x : F) (_ : x ∈ S) : v x ≤ q.natDegree := by
    simpa only [v,ScaleBoard.contact,mul_one] using
      ScaleProfile.ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
  have he' : r.natDegree*(d-2*P.D.natDegree) ≤ m*A :=
    (Nat.mul_le_mul_right _ (show r.natDegree ≤ M by omega)).trans h.low
  have he := (Nat.mul_le_mul_left q.natDegree (effective v hl ho h.base he'
    (charge_mass h₁.nonzero h₂.nonzero hdeg))).trans
    (h.quota q.natDegree r.natDegree hy hm)
  have hcard : S.card+2*P.D.natDegree+4*q.natDegree*W+s.card*W < Fintype.card F := by
    apply lt_of_le_of_lt _ h.sites
    gcongr
  have hroom : (2*q.natDegree+1)*highZ q < t.card := by
    apply lt_of_le_of_lt _ h.room
    gcongr
    omega
  have hkt : q.natDegree < t.card := by
    apply lt_of_le_of_lt _ hroom
    exact (show q.natDegree ≤ 2*q.natDegree+1 by omega).trans (Nat.le_mul_of_pos_right _ hz)
  have hx := contact_flat h₁ h₂ hcop hdeg hg hroom hkt hp le_rfl ht hr rfl hy le_rfl
    hfit (highZ_le.mp le_rfl) (test_y hi hy hp.fac) (test_z hi hy hflat) hcard hprim
  exact hx.trans ((Nat.mul_le_mul_right _ (price_small hk he)).trans (Nat.le_add_right _ _))
end Koala73.Polar.Pin71
end
end

/- PinGenerateMass71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial Finset Koala73.Square ScaleProfile
open scoped Polynomial Classical
variable {F : Type*} [Field F]
variable {M E A d H m w w' : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {P Q : Post F} {q b r : Polynomial (Polynomial (Polynomial F))}
theorem companion_cost
    (sep : Separate S id (poles (P.D*Q.D)) id)
    (ha : ∀ j ∈ poles (P.D*Q.D), ¬ j.map C ∣ (side P Q j).α)
    (hπ : (P.D*Q.D).natDegree = 2*P.D.natDegree)
    (hn : q ≠ 0) (hb : 2*P.D.natDegree ≤ d)
    (hq : ScaleProfile.grade d q ≤ m*A + ScaleProfile.mass P Q q)
    (ho : ∀ x ∈ S, m ≤ ScaleBoard.contact q x (U.eval x))
    (hne : P.D*Q.D ≠ 0) (he : q = b*r) :
    ScaleProfile.grade d b + r.natDegree*(d-2*P.D.natDegree) +
      (∑ x ∈ S, (m-r.natDegree-ScaleBoard.contact b x (U.eval x))) ≤ m*A + ScaleProfile.mass P Q b := by
  subst q
  have hn₁ := left_ne_zero_of_mul hn
  have hn₂ := right_ne_zero_of_mul hn
  have hD : ∑ j ∈ poles (P.D*Q.D), (id j).natDegree * depth (P.D*Q.D) j
      = 2*P.D.natDegree := (depth_sum hne).trans hπ
  have hcost := sep.lift_cost (d:=d-2*P.D.natDegree) (r:=fun x => U.eval x)
    (α:=fun j => (side P Q j).α) (β:=fun j => (side P Q j).β) hD hn₂
  rw [Nat.sub_add_cancel hb] at hcost
  change ScaleProfile.mass P Q r + r.natDegree*(d-2*P.D.natDegree) +
    (∑ x ∈ S, (ScaleBoard.contact r x (U.eval x)-r.natDegree)) ≤ ScaleProfile.grade d r at hcost
  have hsum :
      (∑ x ∈ S, (m-r.natDegree-ScaleBoard.contact b x (U.eval x))) ≤
      ∑ x ∈ S, (ScaleBoard.contact r x (U.eval x)-r.natDegree) := by
    apply sum_le_sum
    intro x hx
    have hr : ScaleBoard.contact (b*r) x (U.eval x) =
        ScaleBoard.contact b x (U.eval x) + ScaleBoard.contact r x (U.eval x) :=
      ord_mul (prime_X_sub_C _) hn₁ hn₂
    have := ho x hx
    omega
  have hmass : ScaleProfile.mass P Q (b*r) = ScaleProfile.mass P Q b + ScaleProfile.mass P Q r :=
    contactMass_mul sep.prime ha hn₁ hn₂
  rw [grade_mul hn₁ hn₂,hmass] at hq
  omega
end Koala73.Polar.Pin71
end
end

/- PinGenerate71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial Finset Koala73.Square ScaleProfile
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {M E A d H m w w' : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {P Q : Post F}
theorem generate_contacts (ht : Instance S U g t A d) (hp : Works P w S t g)
    (hq : Works Q w' S t g) (hc : IsCoprime P.D Q.D)
    (hF : Fast P.D P.α P.β w) (hG : Fast Q.D Q.α Q.β w')
    (h : fastSpace M E d H S.card m P.D.natDegree M w Q.D.natDegree w')
    (he : E ≤ m*A+(M*P.D.natDegree+M*Q.D.natDegree)) (he' : 0 < E)
    (hT : t.Nonempty) (hh : Q.D.natDegree = P.D.natDegree)
    (hb : 2*P.D.natDegree ≤ d) :
    ∃ q : Aj, q ≠ 0 ∧ q.natDegree ≤ M ∧ Fit q E d ∧
      (∀ i, narrow (q.coeff i) H) ∧ Rooted q t g ∧
      ∀ b r : Aj, q = b*r →
        ScaleProfile.grade d b + r.natDegree*(d-2*P.D.natDegree) +
          (∑ x ∈ S, (m-r.natDegree-ScaleBoard.contact b x (U.eval x))) ≤
            m*A + ScaleProfile.mass P Q b := by
  obtain ⟨v,hv,h₁,h₂,h₃⟩ := kernel_fast h U
  obtain ⟨hM,hf,hz⟩ := relation_small (v:=v)
  have hrel := relation_ne hv
  refine ⟨relation v,hrel,hM,fun i hi => (hf i hi).trans (Nat.sub_le _ _),hz,?_,?_⟩
  · intro z hz'
    obtain ⟨T,hs,hA,hu⟩ := ht.rich z hz'
    have hd := forces_fast hp hq hc hF hG hz' hs hu h₁ h₂ h₃
    have hw : Fit (specialize (relation v) z) (E-1) d := hf.mapping (evalRingHom z)
    have hj := hw.eval_le (ht.deg z hz')
    by_contra hn
    have hk := (natDegree_le_of_dvd hd hn).trans hj
    rw [natDegree_mul (pow_ne_zero _ (nodes_ne T))
        (mul_ne_zero (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero)),
      natDegree_mul (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero),
      natDegree_pow,nodes_deg,natDegree_pow,natDegree_pow] at hk
    have := Nat.mul_le_mul_left m hA
    omega
  obtain ⟨z,hz'⟩ := hT
  have hn := mul_ne_zero hp.nonzero hq.nonzero
  have sep := poles_sep hn (hp.free.mul_left hq.free)
  let J := poles (P.D*Q.D)
  let u := depth (P.D*Q.D)
  let α := fun p => (side P Q p).α
  let β := fun p => (side P Q p).β
  have hπ : (P.D*Q.D).natDegree = 2*P.D.natDegree := by
    rw [natDegree_mul hp.nonzero hq.nonzero,hh,two_mul]
  have hsides (j : F[X]) : ∃ w, Works (side P Q j) w S t g ∧
      Fast (side P Q j).D (α j) (β j) w ∧ (side P Q j).exam M E d H M w v = 0 := by
    have Hs : side P Q j = P ∨ side P Q j = Q := by unfold side; split <;> simp
    unfold α β
    rcases Hs with h|h
    · refine ⟨w,?_⟩
      rw [h]
      exact ⟨hp,hF,h₂⟩
    refine ⟨w',?_⟩
    rw [h]
    exact ⟨hq,hG,h₃⟩
  have hi (j : F[X]) (hj : j ∈ J) : IsCoprime (id j) ((α j).map (evalRingHom z)) := by
    obtain ⟨w,h,_,_⟩ := hsides j
    have hj' : j ∣ (side P Q j).D := by
      have hm : depth (P.D*Q.D) j ≠ 0 :=
        (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hj)).ne'
      exact (dvd_pow_self j hm).trans (side_dvd hp.nonzero hq.nonzero hc hj)
    exact (h.clean z hz').of_isCoprime_of_dvd_left hj'
  have ha := sep.clean hi
  have hpins (j : F[X]) (hj : j ∈ J) (i : ℕ) :
      (id j).map C ^ (M*u j-i*u j) ∣ (taylor (β j) (adjust (α j) (relation v))).coeff i := by
    obtain ⟨w,h,f,r⟩ := hsides j
    exact pin_of_marks (sep.prime j hj) (ha j hj) (side_dvd hp.nonzero hq.nonzero hc hj)
      (fun _ hi => read_latch h.nonzero h.first h.second f r hi) i
  have hm := contactMass_ge sep.prime hrel hpins
  change (∑ j ∈ poles (P.D*Q.D), j.natDegree * depth (P.D*Q.D) j) * M ≤
    ScaleProfile.mass P Q (relation v) at hm
  rw [depth_sum hn,hπ,two_mul,add_mul,mul_comm P.D.natDegree] at hm
  have hgrade : ScaleProfile.grade d (relation v) ≤ m*A + ScaleProfile.mass P Q (relation v) := by
    rw [hh] at he
    exact le_trans (weight_iff.mp hf) (by omega)
  have ho (x : F) (hx : x ∈ S) : m ≤ ScaleBoard.contact (relation v) x (U.eval x) := by
    apply le_ord (prime_X_sub_C _) hrel
    intro j
    rw [mul_one]
    exact slots_coeff hv h₁ x hx j
  exact fun _ _ heq => companion_cost sep ha hπ hrel hb hgrade ho hn heq
end Koala73.Polar.Pin71
end
end

/- PinChord71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial Finset
open scoped Polynomial Classical
def Impossible (F : Type*) [Field F] [Fintype F] (p : ℕ) : Prop :=
  ∀ {S t : Finset F} {U : F[X]} {g : F → F[X]} {P Q : Post F}
    {A d m M E H e B : ℕ},
    Instance S U g t A d → Works P 1 S t g → Works Q p S t g → IsCoprime P.D Q.D →
    Fast P.D P.α P.β 1 → Fast Q.D Q.α Q.β p → Q.D.natDegree = P.D.natDegree →
    0 < M → t.Nonempty →
    Profile p (Fintype.card F) t.card S.card P.D.natDegree A d m M E H e B → False
end Koala73.Polar.Pin71
end
end
/- PinImpossible71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H M A k : ℕ} {s S t : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f g : F → F[X]} {c : F}
    {P Q : Post F} {w w' : ℕ}
variable {B : ℕ} {r : Polynomial (Polynomial (Polynomial F))}
variable [Fintype F] [CharP F p] [Fact p.Prime]
theorem impossible : Pin71.Impossible F p := by
  intro S t U g P Q A d m M E H e B ht hp hq hc hF hG hh hM hT h
  obtain ⟨q,hn,hm,hf,hz,hr,ho⟩ := generate_contacts (m:=m) (M:=M) (E:=E) (H:=H)
    ht hp hq hc hF hG (by rw [hh]; exact h.available) (by rw [hh]; exact h.adequate)
    h.live hT hh h.base
  have hpay : Fee A d (tollRate M B (A-d)) t.card S U q := by
    apply fee_all _ hn
    · intro b he hi hy hZ
      obtain ⟨r,rfl⟩ := he
      intro t' g' h₁ h₂ h₃
      exact fee_prime h hp hq hc hh ht.deg hn hm hf (highZ_le.mpr hz) (ho b r rfl)
        hi hy hZ h₁ h₂ h₃
    unfold tollRate
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
  exact h.tight.not_ge ((hpay ht hr le_rfl).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (highZ_le.mpr hz)) (Nat.mul_le_mul_right _ hm)))
end Koala73.Polar.Pin71
end
end
