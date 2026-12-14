import ProximityPrize.SubmissionBinaryLower.GroupOfHighThreeProfile6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407P0Profile

open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5700
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def originalOrder {D : KerD45Data} (S : KerD45Syzygy D) (i : I) : ℕ :=
  if S.isU0 i then resOrdU0 (D.k i) else resOrdU1 (D.k i)

theorem original_order_dvd {D : KerD45Data} (S : KerD45Syzygy D) (i : I) :
    (X-C (BinaryIRSProfile.domain i))^originalOrder S i∣D.ResY := by
  classical
  unfold originalOrder
  split_ifs with h
  · exact D.pow_dvd_ResY_U0 i
  · exact S.pow_dvd_ResY_U1 i h

private theorem count_mixed_orders {F : Type*} [Field F] (j : K→+*F) (inj : Function.Injective j)
    (R : F[X]) (rn : R≠0) (inside : I→ℕ) (outside : Finset F) (r : F→ℕ)
    (apart : ∀ x∈outside,∀ i : I,j (BinaryIRSProfile.domain i)≠x)
    (original : ∀ i,(X-C (j (BinaryIRSProfile.domain i)))^(inside i)∣R)
    (exterior : ∀ x∈outside,(X-C x)^(r x)∣R) :
    (∑ i,inside i)+(∑ x∈outside,r x)≤R.natDegree := by
  classical
  let Nodes := I ⊕ (↥outside)
  let point : Nodes→F := Sum.elim (fun i => j (BinaryIRSProfile.domain i)) Subtype.val
  let ord : Nodes→ℕ := Sum.elim inside (fun x => r x.val)
  have distinct : Function.Injective point := by
    intro a b e
    rcases a with i|x <;> rcases b with k|y
    · exact congrArg Sum.inl (BinaryIRSProfile.domain.injective (inj e))
    · exact (apart y.val y.property i e).elim
    · exact (apart x.val x.property k e.symm).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  have dvd (i : Nodes) (_ : i∈(Finset.univ : Finset Nodes)) : (X-C (point i))^(ord i)∣R := by
    rcases i with i|x
    · exact original i
    · exact exterior x.val x.property
  have b := B6407Table4Common.sum_ord_le_natDegree_of_dvd Finset.univ point distinct R rn ord dvd
  change (∑ i : Nodes,ord i)≤R.natDegree at b
  rw [Fintype.sum_sum_type] at b
  simp only [Nodes,ord,Sum.elim_inl,Sum.elim_inr,Finset.sum_coe_sort] at b
  exact b

private theorem count_orders {F : Type*} [Field F] (j : K→+*F) (inj : Function.Injective j)
    (R : F[X]) (rn : R≠0) (inside : I→ℕ) (outside : Finset F) (r : ℕ)
    (apart : ∀ x∈outside,∀ i : I,j (BinaryIRSProfile.domain i)≠x)
    (original : ∀ i,(X-C (j (BinaryIRSProfile.domain i)))^(inside i)∣R)
    (exterior : ∀ x∈outside,(X-C x)^r∣R) :
    (∑ i,inside i)+r*outside.card≤R.natDegree := by
  have b := count_mixed_orders j inj R rn inside outside (fun _ => r) apart original exterior
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm r] using b

def ExteriorGood {D : KerD45Data} (S : KerD45Syzygy D) (x : L) : Prop :=
  (∀ i : I,ι (BinaryIRSProfile.domain i)≠x) ∧
    taylor (exteriorOrdinate S x) (pointFibre ((mapCPoly ι D.F).coeff 1) x)=
      monomial 2 (((D.gj 1).map ι).eval x) ∧ ((D.gj 1).map ι).eval x≠0 ∧
    ((S.p.comp (X^2)).map ι).eval x≠0


private theorem map_op (a κ J : K[X]) :
    (op a κ J).map ι=op (a.map ι) (κ.map ι) (J.map ι) := by
  simp only [op,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,←derivative_map,←hasseDeriv_map]

private theorem gcd_of_joint_roots (a b : K[X]) (x : L)
    (ha : (a.map ι).eval x=0) (hb : (b.map ι).eval x=0) :
    ((EuclideanDomain.gcd a b).map ι).eval x=0 := by
  rw [EuclideanDomain.gcd_eq_gcd_ab]
  simp [ha,hb]

noncomputable def exceptionalSites (D : KerD45Data) : Finset I :=
  Finset.univ.filter (fun i => (D.gj 2).eval (BinaryIRSProfile.domain i)=0)

/-- Recover simple exterior points from the native Hasse equation. Removing
original points can cost at most the number of exceptional leading fibres. -/
theorem exterior_partition_of_hasse_zero {D : KerD45Data} (S : KerD45Syzygy D)
    (κ : K[X]) (Oz : op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0) :
    ∃ E C₁ : Finset L,
      (denominator (D.gj 2)).natDegree-((D.W_F-5242874)-(denominator (D.gj 2)).natDegree)/2-
        (exceptionalSites D).card≤E.card+C₁.card ∧ Disjoint E C₁ ∧
      (∀ x∈E,ExteriorGood S x) ∧
      (∀ x∈C₁,(∀ i : I,ι (BinaryIRSProfile.domain i)≠x) ∧
        ((spatialContent D).map ι).eval x=0) := by
  let a := (D.gj 2).map ι
  let b := (D.gj 1).map ι
  let c := (D.gj 0).map ι
  let δ := (S.p.comp (X^2)).map ι
  let B := S.R.map ι
  let M := Ndom.map ι
  let C₀ := (spatialContent D).map ι
  let d := (denominator (D.gj 2)).map ι
  have ain := D.g2_ne_zero
  have na : a≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr ain
  obtain ⟨g,ng,gFlat,factor⟩ := denominator_factor (D.gj 2) ain
  have nf : g.map ι≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr ng
  have nd : d≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr
    (denominator_nonzero_and_relation _ ain).1
  have cp : IsCoprime d d.derivative := by
    rw [show d.derivative=(derivative (denominator (D.gj 2))).map ι by rw [derivative_map]]
    exact (reduced_coprime _ ain).map (mapRingHom ι)
  have ff : g.map ι*d=a := by
    change g.map ι*(denominator (D.gj 2)).map ι=(D.gj 2).map ι
    rw [←Polynomial.map_mul,factor]
  have gZ : (g.map ι).derivative=0 := by rw [derivative_map,gFlat,Polynomial.map_zero]
  have ad : a.natDegree≤(D.W_F-5242874) := natDegree_map_le.trans (by simpa [wY] using D.natDegree_gj_le 2)
  obtain ⟨E,size,selected⟩ := simple_roots_of_factorization a 1 (g.map ι) d na one_ne_zero nf nd gZ ff cp
    (D.W_F-5242874) 0 ad (by simp) (IsAlgClosed.splits _)
  have dt : d.natDegree=(denominator (D.gj 2)).natDegree := natDegree_map_eq_of_injective ι.injective _
  rw [dt] at size
  have Oz' : op a (κ.map ι) (M*(b*B^2+c*δ^2))=0 := by
    have e := congrArg (Polynomial.map ι) Oz
    simpa only [map_op,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_zero] using e
  have syz (j : Fin 3) : (((D.gj j).map ι)*B).derivative=δ*((D.Pj j).comp (X^2)).map ι := by
    have e := congrArg (Polynomial.map ι) (syzygy_derivative S j)
    simpa only [←derivative_map,Polynomial.map_mul] using e
  let bad := Finset.univ.filter (fun i : I => (D.gj 2).eval (BinaryIRSProfile.domain i)=0)
  let em : I ↪ L := ⟨fun i => ι (BinaryIRSProfile.domain i),
    fun _ _ e => BinaryIRSProfile.domain.injective (ι.injective e)⟩
  let E' := E \ bad.map em
  have count : E.card≤E'.card+(exceptionalSites D).card := by
    simpa only [E',exceptionalSites,bad,Finset.card_map] using (show E.card≤(E \ bad.map em).card+(bad.map em).card from Finset.card_le_card_sdiff_add_card)
  have away (x : L) (hx : x∈E') (i : I) : ι (BinaryIRSProfile.domain i)≠x := by
    intro eq
    have xa := (selected x (Finset.mem_sdiff.mp hx).1).1
    have iz : (D.gj 2).eval (BinaryIRSProfile.domain i)=0 := by
      rw [←eq] at xa
      exact ι.injective (by simpa only [a,eval_map_apply,map_zero] using xa)
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,iz⟩,eq⟩)
  let plain := E'.filter (fun x => C₀.eval x≠0)
  let common := E'.filter (fun x => C₀.eval x=0)
  have sums : plain.card+common.card=E'.card := by
    simpa only [plain,common,not_ne_iff] using
      (Finset.card_filter_add_card_filter_not (s:=E') (fun x => C₀.eval x≠0))
  refine ⟨plain,common,by omega,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr (fun x hx hy =>
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  · intro x hx
    have hE : x∈E' := (Finset.mem_filter.mp hx).1
    have xc : C₀.eval x≠0 := (Finset.mem_filter.mp hx).2
    have apart := away x hE
    obtain ⟨xa,xad,_⟩ := selected x (Finset.mem_sdiff.mp hE).1
    have xm : M.eval x≠0 := map_locator_at x apart
    have off : ¬(b.eval x=0∧c.eval x=0) := by
      intro h
      have e := gcd_of_joint_roots (D.gj 1) (D.gj 0) x h.1 h.2
      exact xc (gcd_of_joint_roots (D.gj 2) _ x xa e)
    have pp : δ.eval x=0 → B.eval x=0 → B.derivative.eval x≠0 := by
      have eqδ : δ=(S.p.map ι).comp (X^2) := by simp [δ,Polynomial.map_comp]
      have eqB : B=(S.b.map ι).comp (X^2)+X*(S.c.map ι).comp (X^2) := by
        simp [B,KerD45Syzygy.R,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul]
      rw [eqδ,eqB]
      exact no_joint_syzygy_zero _ _ _ (syzygy_no_joint_roots S) x
    have δn := denominator_nonzero_at_simple_root a b c δ B _ _ _ x xa xad off pp (syz 2) (syz 1) (syz 0)
    obtain ⟨bn,root⟩ := exterior_quadratic a b c δ B M (κ.map ι) x Oz' xa xad xm δn off
    refine ⟨apart,?_,bn,δn⟩
    let y := exteriorOrdinate S x
    have r : b.eval x*y^2+c.eval x=0 := root
    rw [slope_at_point]
    change taylor y (C (a.eval x)*X^4+C (b.eval x)*X^2+C (c.eval x))=_
    rw [xa,C_0,zero_mul,zero_add]
    simp only [map_add,taylor_mul,taylor_C,taylor_X_pow]
    rw [add_pow_char _ _ 2,mul_add,←map_pow,←C_mul,add_assoc,←map_add,r,map_zero,add_zero,
      C_mul_X_pow_eq_monomial]

  · intro x hx
    exact ⟨away x (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩


theorem simple_exterior_partition_of_hasse_zero {D : KerD45Data} (S : KerD45Syzygy D)
    (κ : K[X]) (Oz : op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0) :
    ∃ E C₁ : Finset L,
      (denominator (D.gj 2)).natDegree-((D.W_F-5242874)-(denominator (D.gj 2)).natDegree)/2-
        (exceptionalSites D).card≤E.card+C₁.card ∧ Disjoint E C₁ ∧
      (∀ x∈E,((D.gj 2).map ι).eval x=0 ∧ ((D.gj 2).map ι).derivative.eval x≠0 ∧ ExteriorGood S x) ∧
      (∀ x∈C₁,(∀ i : I,ι (BinaryIRSProfile.domain i)≠x) ∧
        ((spatialContent D).map ι).eval x=0) := by
  let a := (D.gj 2).map ι
  let b := (D.gj 1).map ι
  let c := (D.gj 0).map ι
  let δ := (S.p.comp (X^2)).map ι
  let B := S.R.map ι
  let M := Ndom.map ι
  let C₀ := (spatialContent D).map ι
  let d := (denominator (D.gj 2)).map ι
  have ain := D.g2_ne_zero
  have na : a≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr ain
  obtain ⟨g,ng,gFlat,factor⟩ := denominator_factor (D.gj 2) ain
  have nf : g.map ι≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr ng
  have nd : d≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr
    (denominator_nonzero_and_relation _ ain).1
  have cp : IsCoprime d d.derivative := by
    rw [show d.derivative=(derivative (denominator (D.gj 2))).map ι by rw [derivative_map]]
    exact (reduced_coprime _ ain).map (mapRingHom ι)
  have ff : g.map ι*d=a := by
    change g.map ι*(denominator (D.gj 2)).map ι=(D.gj 2).map ι
    rw [←Polynomial.map_mul,factor]
  have gZ : (g.map ι).derivative=0 := by rw [derivative_map,gFlat,Polynomial.map_zero]
  have ad : a.natDegree≤(D.W_F-5242874) := natDegree_map_le.trans (by simpa [wY] using D.natDegree_gj_le 2)
  obtain ⟨E,size,selected⟩ := simple_roots_of_factorization a 1 (g.map ι) d na one_ne_zero nf nd gZ ff cp
    (D.W_F-5242874) 0 ad (by simp) (IsAlgClosed.splits _)
  have dt : d.natDegree=(denominator (D.gj 2)).natDegree := natDegree_map_eq_of_injective ι.injective _
  rw [dt] at size
  have Oz' : op a (κ.map ι) (M*(b*B^2+c*δ^2))=0 := by
    have e := congrArg (Polynomial.map ι) Oz
    simpa only [map_op,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_zero] using e
  have syz (j : Fin 3) : (((D.gj j).map ι)*B).derivative=δ*((D.Pj j).comp (X^2)).map ι := by
    have e := congrArg (Polynomial.map ι) (syzygy_derivative S j)
    simpa only [←derivative_map,Polynomial.map_mul] using e
  let bad := Finset.univ.filter (fun i : I => (D.gj 2).eval (BinaryIRSProfile.domain i)=0)
  let em : I ↪ L := ⟨fun i => ι (BinaryIRSProfile.domain i),
    fun _ _ e => BinaryIRSProfile.domain.injective (ι.injective e)⟩
  let E' := E \ bad.map em
  have count : E.card≤E'.card+(exceptionalSites D).card := by
    simpa only [E',exceptionalSites,bad,Finset.card_map] using (show E.card≤(E \ bad.map em).card+(bad.map em).card from Finset.card_le_card_sdiff_add_card)
  have away (x : L) (hx : x∈E') (i : I) : ι (BinaryIRSProfile.domain i)≠x := by
    intro eq
    have xa := (selected x (Finset.mem_sdiff.mp hx).1).1
    have iz : (D.gj 2).eval (BinaryIRSProfile.domain i)=0 := by
      rw [←eq] at xa
      exact ι.injective (by simpa only [a,eval_map_apply,map_zero] using xa)
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,iz⟩,eq⟩)
  let plain := E'.filter (fun x => C₀.eval x≠0)
  let common := E'.filter (fun x => C₀.eval x=0)
  have sums : plain.card+common.card=E'.card := by
    simpa only [plain,common,not_ne_iff] using
      (Finset.card_filter_add_card_filter_not (s:=E') (fun x => C₀.eval x≠0))
  refine ⟨plain,common,by omega,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr (fun x hx hy =>
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  · intro x hx
    have hE : x∈E' := (Finset.mem_filter.mp hx).1
    have xc : C₀.eval x≠0 := (Finset.mem_filter.mp hx).2
    have apart := away x hE
    obtain ⟨xa,xad,_⟩ := selected x (Finset.mem_sdiff.mp hE).1
    have xm : M.eval x≠0 := map_locator_at x apart
    have off : ¬(b.eval x=0∧c.eval x=0) := by
      intro h
      have e := gcd_of_joint_roots (D.gj 1) (D.gj 0) x h.1 h.2
      exact xc (gcd_of_joint_roots (D.gj 2) _ x xa e)
    have pp : δ.eval x=0 → B.eval x=0 → B.derivative.eval x≠0 := by
      have eqδ : δ=(S.p.map ι).comp (X^2) := by simp [δ,Polynomial.map_comp]
      have eqB : B=(S.b.map ι).comp (X^2)+X*(S.c.map ι).comp (X^2) := by
        simp [B,KerD45Syzygy.R,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul]
      rw [eqδ,eqB]
      exact no_joint_syzygy_zero _ _ _ (syzygy_no_joint_roots S) x
    have δn := denominator_nonzero_at_simple_root a b c δ B _ _ _ x xa xad off pp (syz 2) (syz 1) (syz 0)
    obtain ⟨bn,root⟩ := exterior_quadratic a b c δ B M (κ.map ι) x Oz' xa xad xm δn off
    refine ⟨xa,xad,apart,?_,bn,δn⟩
    let y := exteriorOrdinate S x
    have r : b.eval x*y^2+c.eval x=0 := root
    rw [slope_at_point]
    change taylor y (C (a.eval x)*X^4+C (b.eval x)*X^2+C (c.eval x))=_
    rw [xa,C_0,zero_mul,zero_add]
    simp only [map_add,taylor_mul,taylor_C,taylor_X_pow]
    rw [add_pow_char _ _ 2,mul_add,←map_pow,←C_mul,add_assoc,←map_add,r,map_zero,add_zero,
      C_mul_X_pow_eq_monomial]

  · intro x hx
    exact ⟨away x (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩


noncomputable def fitLoad (D : KerD45Data) : ℕ :=
  ∑ i∈D.Az, (2*D.k i-1)

/-- Spatial content roots outside the evaluation domain share a degree budget
with the original fit orders, even at native exceptional fibres. -/
theorem exterior_content_card_le {D : KerD45Data} (T : Finset L)
    (away : ∀ x∈T,∀ i : I,ι (BinaryIRSProfile.domain i)≠x)
    (roots : ∀ x∈T,((spatialContent D).map ι).eval x=0) :
    T.card≤D.W_F-wY+1-fitLoad D := by
  let f := D.f1.eval D.P
  let F := f.map ι
  have fn : F≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr D.f1_eval_P_ne_zero
  have dv : spatialContent D∣f := by
    have d10 : spatialContent D∣EuclideanDomain.gcd (D.gj 1) (D.gj 0) := EuclideanDomain.gcd_dvd_right _ _
    have dj : ∀ j : Fin 3,spatialContent D∣D.gj j := by
      intro j
      fin_cases j
      · exact d10.trans (EuclideanDomain.gcd_dvd_right _ _)
      · exact d10.trans (EuclideanDomain.gcd_dvd_left _ _)
      · exact content_dvd_g2 D
    unfold f
    rw [D.f1_eq_sum,←coe_evalRingHom,map_sum]
    apply Finset.dvd_sum
    intro j _
    simp only [coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X]
    exact dvd_mul_of_dvd_left (dj j) _
  let inside (i : I) := if i∈D.Az then 2*D.k i-1 else 0
  have original (i : I) : (X-C (ι (BinaryIRSProfile.domain i)))^(inside i)∣F := by
    unfold inside
    split_ifs with h
    · have d := _root_.map_dvd (Polynomial.mapRingHom ι) (D.pow_dvd_f1_eval_P i h)
      simpa only [F,f,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
        Polynomial.map_C] using d
    · rw [pow_zero]
      exact one_dvd _
  have extra (x : L) (hx : x∈T) : (X-C x)^1∣F := by
    rw [pow_one]
    exact (dvd_iff_isRoot.mpr (roots x hx)).trans (_root_.map_dvd (mapRingHom ι) dv)
  have q := count_orders ι ι.injective F fn inside T 1 away original extra
  have sum_eq : (∑ i,inside i)=fitLoad D := by
    unfold inside fitLoad
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [sum_eq,one_mul,natDegree_map_eq_of_injective ι.injective] at q
  have d := q.trans D.natDegree_f1_eval_P_le
  omega

private theorem combined_exterior_budget {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0=0)
    (E T : Finset L) (disjoint : Disjoint E T) (en : ∀ x∈E,ExteriorGood S x)
    (tc : ∀ x∈T,(∀ i : I,ι (BinaryIRSProfile.domain i)≠x) ∧
      ((spatialContent D).map ι).eval x=0) :
    (∑ i,originalOrder S i)+10*E.card+5*T.card≤9*D.W_F-25*wY+5 := by
  have original (i : I) : (X-C (ι (BinaryIRSProfile.domain i)))^(originalOrder S i)∣D.ResY.map ι := by
    have t := _root_.map_dvd (Polynomial.mapRingHom ι) (original_order_dvd S i)
    simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C] using t
  have rn := (Polynomial.map_ne_zero_iff ι.injective).mpr D.ResY_ne_zero
  let ord (x : L) := if x∈E then 10 else 5
  have away (x : L) (hx : x∈E∪T) (i : I) : ι (BinaryIRSProfile.domain i)≠x := by
    rcases Finset.mem_union.mp hx with h|h
    · exact (en x h).1 i
    · exact (tc x h).1 i
  have exterior (x : L) (hx : x∈E∪T) : (X-C x)^(ord x)∣D.ResY.map ι := by
    by_cases he : x∈E
    · simp only [ord,if_pos he]
      obtain ⟨_,q,b,d⟩ := en x he
      exact ten_orders_at_common_point S p0 x d b q
    · simp only [ord,if_neg he]
      have ht : x∈T := (Finset.mem_union.mp hx).resolve_left he
      have q : (X-C x)∣(spatialContent D).map ι := dvd_iff_isRoot.mpr (tc x ht).2
      have all := _root_.map_dvd (mapRingHom ι) (content_resultant_dvd D)
      exact (pow_dvd_pow_of_dvd q 5).trans
        (by simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow] using all)
  have room := count_mixed_orders ι ι.injective (D.ResY.map ι) rn (originalOrder S)
    (E∪T) ord away original exterior
  have es : (∑ x∈E,ord x)=10*E.card := by
    calc
      _=∑ _x∈E,10 := Finset.sum_congr rfl (fun x hx => if_pos hx)
      _=_ := by simp [nsmul_eq_mul,Nat.mul_comm]
  have ts : (∑ x∈T,ord x)=5*T.card := by
    calc
      _=∑ _x∈T,5 := Finset.sum_congr rfl (fun x hx => if_neg
        (fun he => Finset.disjoint_left.mp disjoint he hx))
      _=_ := by simp [nsmul_eq_mul,Nat.mul_comm]
  rw [Finset.sum_union disjoint,es,ts,natDegree_map_eq_of_injective ι.injective] at room
  exact (by omega : _≤D.ResY.natDegree).trans D.natDegree_ResY_le

/-- The zero-P₀ bound with a five-order refund for exterior content roots.
The fit slack is a natural subtraction, including at order zero. -/
theorem exterior_content_denominator_bound {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0=0)
    (κ : K[X]) (Oz : op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0) :
    15*(denominator (D.gj 2)).natDegree+(∑ i,originalOrder S i)≤
      (9*D.W_F-25*wY+5)+5*(D.W_F-5242874)+10*(exceptionalSites D).card+
        5*(D.W_F-wY+1-fitLoad D) := by
  obtain ⟨E,T,count,disjoint,en,tc⟩ := exterior_partition_of_hasse_zero S κ Oz
  have room := combined_exterior_budget S p0 E T disjoint en tc
  have c := exterior_content_card_le T (fun x hx => (tc x hx).1) (fun x hx => (tc x hx).2)
  have top := D.natDegree_gj_le 2
  obtain ⟨g,gn,_,factor⟩ := denominator_factor (D.gj 2) D.g2_ne_zero
  have dn := (denominator_nonzero_and_relation _ D.g2_ne_zero).1
  rw [←factor,natDegree_mul gn dn] at top
  norm_num [wY] at top
  omega







noncomputable def highPlaneSites {D : KerD45Data} (S : KerD45Syzygy D) : Finset I :=
  (planeIndices S).filter (fun i => 2≤D.k i)

private theorem receiver_cube_high (D : KerD45Data) (i : I) (high : 2≤D.k i) :
    (X-C (BinaryIRSProfile.domain i))^3∣
      D.gj 2*(C (D.y i))^4+D.gj 1*(C (D.y i))^2+D.gj 0 := by
  set x := BinaryIRSProfile.domain i
  set y := D.y i
  have f1_at : D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0 := by
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [eval_add,eval_mul,eval_C,eval_pow,eval_X]
    ring
  have shift : (D.f1.eval (C y)).comp (C x+X)=(shiftBi x y D.f1).coeff 0 := by
    rw [coeff_zero_eq_eval_zero]
    unfold shiftBi
    rw [eval_comp,eval_add,eval_C,eval_X,add_zero]
    have e := (Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=D.f1) (C y)).symm
    simpa only [coe_compRingHom,C_comp] using e
  rw [←f1_at]
  apply pow_dvd_of_shift_coeff_zero _ x _
  intro j hj
  rw [shift]
  exact (D.local_biMult_f0_f1 i).2 j 0 (by omega)

private theorem receiver_middle_zero_high (D : KerD45Data) (i : I) (high : 2≤D.k i) :
    (D.gj 1).eval (BinaryIRSProfile.domain i)=0 := by
  set x := BinaryIRSProfile.domain i
  set y := D.y i
  have s := (D.local_biMult_f0_f1 i).2
  have e := s 0 2 (by omega)
  change ((shiftBi x y D.f1).coeff 2).coeff 0=0 at e
  rw [D.shiftBi_f1_eq,Fin.sum_univ_three] at e
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] at e
  norm_num at e
  simpa [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_comp,
    KerD45Data.A1sh,KerD45Data.Bsh,KerD45Data.gj] using e

private theorem zero_of_four_orders {F J : Type*} [Field F]
    (s : Finset J) (x : J→F) (inj : Function.Injective x) (P : F[X])
    (localDvd : ∀ i∈s,(X-C (x i))^4∣P) (d : P.natDegree<4*s.card) : P=0 := by
  by_contra pn
  have b := sum_ord_le_natDegree_of_dvd s x inj P pn (fun _ => 4) localDvd
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at b
  omega

set_option maxRecDepth 800 in
set_option maxHeartbeats 500000 in
theorem hasse_zero_of_high_sites_with_coefficient {D : KerD45Data} (S : KerD45Syzygy D)
    (budget : 2*(D.gj 2).natDegree+
      (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree<4*(highPlaneSites S).card) :
    ∃ κ : K[X], κ.natDegree ≤ 0 ∧ hasseDeriv 2 Ndom = κ*Ndom.derivative ∧
      op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0 := by
  obtain ⟨κ,kd,hκ⟩ := locator_operator_coefficient
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  let R := S.R
  let G := highPlaneSites S
  let H := Ndom*(b*R^2+c*δ^2)
  let P := op a κ H
  refine ⟨κ,kd,hκ,?_⟩
  change P=0
  have d : P.natDegree<4*G.card := (op_degree a κ H a.natDegree H.natDegree le_rfl kd le_rfl).trans_lt budget
  apply zero_of_four_orders G BinaryIRSProfile.domain BinaryIRSProfile.domain.injective P _ d
  intro i hi
  change i∈highPlaneSites S at hi
  unfold highPlaneSites at hi
  obtain ⟨on,high⟩ := Finset.mem_filter.mp hi
  exact op_local_dvd a b c δ R Ndom κ hκ (derivative_comp_square _)
    (BinaryIRSProfile.domain i) (D.y i) (locator_root i) (in_plane_value S on)
    (receiver_middle_zero_high D i high) (receiver_cube_high D i high)






private theorem fit_profile_charge_le (D : KerD45Data) :
    (D.Az.filter (fun i => D.k i=1)).card+
      3*(D.Az.filter (fun i => D.k i=2)).card+
      5*(D.Az.filter (fun i => 3≤D.k i)).card≤fitLoad D := by
  have count (P : I→Prop) [DecidablePred P] (n : ℕ) :
      (∑ i∈D.Az,if P i then n else 0)=n*(D.Az.filter P).card := by
    rw [←Finset.sum_filter]
    simp [nsmul_eq_mul,Nat.mul_comm]
  have h : ∀ i : I, (if D.k i=1 then 1 else 0)+(if D.k i=2 then 3 else 0)+
      (if 3≤D.k i then 5 else 0)≤2*D.k i-1 := by
    intro i
    split_ifs <;> omega
  have e := Finset.sum_le_sum (s:=D.Az) (fun i _ => h i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,count _ 1,count _ 3,count _ 5,one_mul] at e
  exact e

/-- Express the native fit slack using the signed Table 4 gap. The
subtraction of order-zero fits precedes the conversion to naturals. -/
theorem fit_slack_le_signed_gap (D : KerD45Data) :
    D.W_F-wY+1-fitLoad D≤
      (B6401FactorBound.G_val D.W_F D.k D.Az-((D.Az.filter (fun i => D.k i=0)).card:ℤ)).toNat := by
  have f := fit_profile_charge_le D
  have w := D.hWF_lo
  unfold B6401FactorBound.G_val
  norm_num [wY] at w ⊢
  omega

theorem exterior_content_denominator_signed_bound {D : KerD45Data}
    (S : KerD45Syzygy D) (p0 : S.P0=0)
    (κ : K[X]) (Oz : op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0) :
    15*(denominator (D.gj 2)).natDegree+(∑ i,originalOrder S i)≤
      (9*D.W_F-25*wY+5)+5*(D.W_F-5242874)+10*(exceptionalSites D).card+
        5*(B6401FactorBound.G_val D.W_F D.k D.Az-((D.Az.filter (fun i => D.k i=0)).card:ℤ)).toNat := by
  exact (exterior_content_denominator_bound S p0 κ Oz).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 5 (fit_slack_le_signed_gap D)) _)





end ProximityPrize.SubmissionBinaryLower.B6407P0Profile
