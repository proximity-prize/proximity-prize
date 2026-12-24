-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart091

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "η" => algebraMap F[X] (FractionRing F[X])
variable {m n d : ℕ} {U G f : F[X]} {q P r : Polynomial F[X]} {S H : Finset F}
theorem charge_one [Algebra.EssFiniteType ℤ F[X]]
    (he : q.natDegree = m) (hm : 0 < m) (hs : (q.map η).Separable)
    (hh : H ⊆ S) (hu : ∀ x ∈ H, f.eval x = U.eval x) (hf : q.eval f = 0)
    (hr : r.natDegree ≤ m) (hn : r.eval f ≠ 0)
    (hd : (r.eval f).natDegree ≤ ((derivative q).eval f).natDegree + d)
    (hg : G ≠ 0) (hp : P ≠ 0)
    (h0 : bare m (nodes S) U q = C G * P)
    (h1 : ∀ i, G ∣ (probe m m (nodes S) U q (derivative q) (byCoeff (speed F) q) r).coeff i) :
    H.card ≤ P.content.natDegree + d := by
  have hq : q ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at he
    omega
  have hj : (derivative q).natDegree < m :=
    (natDegree_derivative_lt (show q.natDegree ≠ 0 by omega)).trans_eq he
  have ha : ((X - C U)*derivative q).natDegree ≤ m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C]
    omega
  have hb : (C (nodes S)*byCoeff (speed F) q).natDegree ≤ m :=
    (natDegree_C_mul_le ..).trans ((byCoeff_le ..).trans_eq he)
  have hc : (C (nodes S)*derivative q).natDegree ≤ m :=
    (natDegree_C_mul_le ..).trans hj.le
  obtain ⟨T,hT,ht⟩ := detect he hq hs hf ha hb hc hr hg h1
  rw [← nodes_deg H]
  exact meter hg hp (h0.symm.trans hT) (hit_divides hh hu hf) ht hn hd
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A : Type*} [CommRing A] {a b : A} {e h m n : ℕ}
structure Size (A : Type*) [CommRing A] where
  ok : A → ℕ → Prop
  up : ∀ {a e h}, ok a e → e ≤ h → ok a h
  zero : ∀ e, ok 0 e
  one : ok 1 0
  add : ∀ {a b e}, ok a e → ok b e → ok (a+b) e
  neg : ∀ {a e}, ok a e → ok (-a) e
  mul : ∀ {a b e h}, ok a e → ok b h → ok (a*b) (e+h)
namespace Size
variable (d : Size A)
theorem sum_ok {I : Type*} {s : Finset I} {f : I → A}
    (h : ∀ i ∈ s, d.ok (f i) e) : d.ok (∑ i ∈ s, f i) e := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact d.zero e
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact d.add (h i (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))
theorem prod_ok {I : Type*} {s : Finset I} {f : I → A}
    (h : ∀ i ∈ s, d.ok (f i) e) : d.ok (∏ i ∈ s, f i) (s.card*e) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,card_empty,zero_mul]; exact d.one
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact d.mul (h i (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))
def lift : Size A[X] where
  ok q E := ∀ i, d.ok (q.coeff i) E
  up hp hh i := d.up (hp i) hh
  zero E i := by rw [coeff_zero]; exact d.zero _
  one i := by rw [coeff_one]; split; exact d.one; exact d.zero _
  add hp hq i := by rw [coeff_add]; exact d.add (hp i) (hq i)
  neg hp i := by rw [coeff_neg]; exact d.neg (hp i)
  mul hp hq i := by
    rw [coeff_mul]
    apply d.sum_ok
    exact fun j _ => d.mul (hp _) (hq _)
def deg (A : Type*) [CommRing A] : Size A[X] where
  ok q E := q.natDegree ≤ E
  up hp hh := hp.trans hh
  zero E := by simp
  one := by simp
  add := natDegree_add_le_of_degree_le
  neg hp := by rw [natDegree_neg]; exact hp
  mul hp hq := natDegree_mul_le.trans (Nat.add_le_add hp hq)
theorem res {q r : A[X]} (m n : ℕ) (hq : d.lift.ok q e) (hr : d.lift.ok r h) :
    d.ok (resultant q r m n) (m*h+n*e) := by
  let M := q.sylvester r m n
  have hl (i : Fin (m + n)) (l : Fin m) : d.ok (M i (l.castAdd n)) h := by
    simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split
    · apply hr
    · apply d.zero
  have hu (i : Fin (m + n)) (l : Fin n) : d.ok (M i (l.natAdd m)) e := by
    simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split
    · apply hq
    · apply d.zero
  change d.ok M.det _
  rw [Matrix.det_apply]
  apply d.sum_ok
  intro π _
  have hp : d.ok (∏ i, M (π i) i) (m*h+n*e) := by
    rw [Fin.prod_univ_add]
    apply d.mul
    · simpa only [card_univ,Fintype.card_fin] using
        d.prod_ok (s:=univ) (f:=fun l : Fin m => M (π (l.castAdd n)) (l.castAdd n))
          (fun l _ => hl _ l)
    · simpa only [card_univ,Fintype.card_fin] using
        d.prod_ok (s:=univ) (f:=fun l : Fin n => M (π (l.natAdd m)) (l.natAdd m))
          (fun l _ => hu _ l)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hh | hh
  · simpa [hh] using hp
  · simpa [hh] using d.neg hp
end Size
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
namespace Size
variable {A : Type*} [CommRing A] {e h m n : ℕ}
    {a b c q : A[X]} {l U : A} (d : Size A)
theorem c_ok {v : A} (hv : d.ok v h) : d.lift.ok (C v) h := by
  intro j
  rw [coeff_C]
  split
  · exact hv
  exact d.zero _
theorem x_ok (h : ℕ) : d.lift.ok X h := by
  intro j
  rw [coeff_X]
  split
  · exact d.up d.one (Nat.zero_le _)
  exact d.zero _
theorem xp_ok (n : ℕ) : d.lift.ok (X^n) 0 := by
  intro j
  rw [coeff_X_pow]
  split
  · exact d.one
  exact d.zero _
theorem cast_ok (n : ℕ) : d.ok n 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; apply d.zero
  | succ n ih => rw [Nat.cast_succ]; exact d.add ih d.one
theorem der_ok (hq : d.lift.ok q e) : d.lift.ok (derivative q) e := by
  intro j
  rw [coeff_derivative]
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_zero] using d.mul (hq (j+1)) (d.cast_ok (j+1))
theorem poly_ok (hq : d.lift.ok q e) : d.lift.lift.ok (q.map C) e := by
  intro j
  rw [coeff_map]
  exact d.c_ok (hq j)
theorem prod_ok_xp (hq : d.lift.ok q e) (i : ℕ) :
    d.lift.lift.ok (q.map C * C (X^i)) e :=
  d.lift.lift.mul (d.poly_ok hq) (d.lift.c_ok (d.xp_ok i))
theorem box (ha : d.lift.ok a e) (hb : d.lift.ok b e)
    (hc : d.lift.ok c e) :
    d.lift.lift.ok (cubic a b c 0) e := by
  simp only [cubic,Polynomial.map_zero,zero_mul,add_zero]
  apply d.lift.lift.add _ (d.prod_ok_xp hc 2)
  apply d.lift.lift.add (d.poly_ok ha)
  simpa only [pow_one] using d.prod_ok_xp hb 1
theorem box_probe (m : ℕ) (hl : d.ok l h) (hu : d.ok U h)
    (hq : d.lift.ok q e) (ha : d.lift.ok a e) (hb : d.lift.ok b e) :
    d.lift.ok (probe m m l U q a b 0) (m*(h+e)+m*e) := by
  apply d.lift.res m m (d.poly_ok hq)
  apply d.box
  · rw [sub_eq_add_neg]
    exact d.lift.mul (d.lift.add (d.x_ok h) (d.lift.neg (d.c_ok hu))) ha
  · exact d.lift.mul (d.c_ok hl) hb
  · exact d.lift.mul (d.c_ok hl) ha
end Size
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A L : Type*} [CommRing A] [CommRing L] {m e H n : ℕ}
    {q : Polynomial (Polynomial A)} {l U : Polynomial A}
def seed (m : ℕ) (l U : A[X]) (q : Polynomial (Polynomial A)) :=
  probe m m l U q (derivative q) (byCoeff (speed A) q) 0
def extra (m : ℕ) (l U : A[X]) (q : Polynomial (Polynomial A)) (d : Derivation ℤ A A) :=
  probe m m l U q (derivative q) (byCoeff (speed A) q) (byCoeff (byCoeff d) q)
theorem seed_deg {q : Polynomial (Polynomial A)}
    (hl : l.natDegree ≤ n) (hu : U.natDegree ≤ n) (hq : ∀ i, (q.coeff i).natDegree ≤ e) :
    ∀ i, ((seed m l U q).coeff i).natDegree ≤ m*(n+e)+m*e := by
  apply (Size.deg A).box_probe m hl hu hq ((Size.deg A).der_ok hq)
  intro i
  rw [byCoeff_at,speed_eq]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hq i))
theorem seed_height (d : Size A) (hl : d.lift.ok l 0) (hu : d.lift.ok U 0)
    (hq : d.lift.lift.ok q H) : d.lift.lift.ok (seed m l U q) (2*m*H) := by
  have hb : d.lift.lift.ok (byCoeff (speed A) q) H := by
    intro i
    rw [byCoeff_at,speed_eq]
    exact d.der_ok (hq i)
  have h := d.lift.box_probe m hl hu hq (d.lift.der_ok hq) hb
  rw [zero_add,← two_mul,← mul_assoc] at h
  exact h
theorem box_width [Nontrivial A] (a b c : A[X]) :
    (Size.deg A).lift.ok (cubic a b c 0) 2 := by
  simp only [cubic,Polynomial.map_zero,zero_mul,add_zero]
  intro i
  rw [coeff_add,coeff_add,coeff_mul_C,coeff_mul_C,coeff_map,coeff_map,coeff_map]
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_C_mul_le ..).trans (by simp)
  exact (natDegree_C_mul_le ..).trans (by simp)
theorem seed_width [Nontrivial A] : (seed m l U q).natDegree ≤ 2*m := by
  have hq : (Size.deg A[X]).lift.ok (q.map C) 0 := by
    intro i
    rw [coeff_map]
    exact (natDegree_C _).le
  rw [mul_comm,← Nat.add_zero (m*2),← Nat.mul_zero m]
  apply (Size.deg A[X]).res m m hq
  apply box_width
theorem seed_map (ψ : A →+* L) : (seed m l U q).map (mapRingHom ψ) =
    seed m (l.map ψ) (U.map ψ) (q.map (mapRingHom ψ)) := by
  have hd (p : A[X]) : speed L (mapRingHom ψ p) = mapRingHom ψ (speed A p) := by
    rw [speed_eq,speed_eq,coe_mapRingHom,derivative_map]
  rw [seed,seed,probe_map,byCoeff_commute hd,derivative_map,Polynomial.map_zero]
  rfl
theorem extra_map (ψ : A →+* L) {d : Derivation ℤ A A} {D : Derivation ℤ L L}
    (hd : ∀ a, D (ψ a) = ψ (d a)) : (extra m l U q d).map (mapRingHom ψ) =
    extra m (l.map ψ) (U.map ψ) (q.map (mapRingHom ψ)) D := by
  have hs (p : A[X]) : speed L (mapRingHom ψ p) = mapRingHom ψ (speed A p) := by
    rw [speed_eq,speed_eq,coe_mapRingHom,derivative_map]
  have hv (p : A[X]) : byCoeff D (mapRingHom ψ p) = mapRingHom ψ (byCoeff d p) :=
    byCoeff_commute hd p
  rw [extra,extra,probe_map,byCoeff_commute hs,derivative_map,byCoeff_commute hv]
  rfl
end Koala73.Polar
end
end
