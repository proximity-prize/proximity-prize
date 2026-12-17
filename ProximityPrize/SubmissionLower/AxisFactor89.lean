import ProximityPrize.SubmissionLower.AxisSingle89
import ProximityPrize.SubmissionLower.Band78_OrdCoreS2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
namespace Research6966.AxisWitness89
noncomputable section
open K1_14 K1_14_3 Polynomial Finset
open Research6969
open Pade.Native (Sep sheets parent_witness sheets_iff stable)
open PadeNativeQuotient (Native)
open scoped Polynomial Classical
@[instance_reducible] private def seedGCD89 : NormalizedGCDMonoid Seeds := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (σ := Fin 2)
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := Seeds)
  exact UniqueFactorizationMonoid.toNormalizedGCDMonoid Seeds

def Triple98 (f : Equation) : Prop :=
  ∃ H R Rz : Equation, f=H*(R*Rz) ∧ H.natDegree ≤ 29 ∧ R.natDegree ≤ 29 ∧ Rz.natDegree ≤ 29

def Large98 (f : Equation) : Prop :=
  ∃ H R : Equation, f=H*R ∧ R.natDegree ≤ 29 ∧ 30 ≤ H.natDegree ∧ Irreducible H

theorem split89 (n : ℕ) {f : Equation} (pr : f.IsPrimitive)
    (lo : 30 ≤ f.natDegree) (hi : f.natDegree ≤ 46) (le : f.natDegree ≤ n) :
    Triple98 f ∨ Large98 f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    by_cases irr : Irreducible f
    · exact Or.inr ⟨f,1,(mul_one _).symm,by simp,lo,irr⟩
    have nu : ¬IsUnit f := by
      intro u
      have := natDegree_eq_zero_of_isUnit u
      omega
    obtain ⟨a,b,eq,na,nb⟩ : ∃ a b : Equation, f = a*b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
      by_contra! h
      exact irr ⟨nu, fun a b he => or_iff_not_imp_left.mpr (h a b he)⟩
    have takeBig (a b : Equation) (eq : f=a*b) (nb : ¬ IsUnit b) (big : 30 ≤ a.natDegree) :
        Triple98 f ∨ Large98 f := by
      have ap := isPrimitive_of_dvd pr (show a∣f from ⟨b,eq⟩)
      have bp := isPrimitive_of_dvd pr (show b∣f from ⟨a,eq.trans (mul_comm ..)⟩)
      have pos : b.natDegree ≠ 0 := fun h => nb (JointOwnership.zero_grade_unit bp h)
      have deg := congrArg natDegree eq
      rw [natDegree_mul ap.ne_zero bp.ne_zero] at deg
      rcases ih ap big (by omega) (by omega) with ⟨H,R,Rz,cut,hh,rr,zz⟩ | ⟨H,R,cut,_,hg,ir⟩
      · left
        have nz := (cut ▸ ap.ne_zero : H*(R*Rz) ≠ 0)
        have hn := left_ne_zero_of_mul nz
        have qn := right_ne_zero_of_mul nz
        have rn := left_ne_zero_of_mul qn
        have zn := right_ne_zero_of_mul qn
        have ds := congrArg natDegree cut
        rw [natDegree_mul hn qn,natDegree_mul rn zn] at ds
        by_cases merge : H.natDegree+R.natDegree ≤ 29
        · exact ⟨H*R,Rz,b,by rw [eq,cut]; ac_rfl,natDegree_mul_le.trans merge,zz,by omega⟩
        exact ⟨H,R,Rz*b,by rw [eq,cut]; ac_rfl,hh,rr,natDegree_mul_le.trans (by omega)⟩
      · right
        have nz := (cut ▸ ap.ne_zero : H*R ≠ 0)
        have ds := congrArg natDegree cut
        rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at ds
        exact ⟨H,R*b,by rw [eq,cut,mul_assoc],natDegree_mul_le.trans (by omega),hg,ir⟩
    by_cases ca : 30 ≤ a.natDegree
    · exact takeBig a b eq nb ca
    by_cases cb : 30 ≤ b.natDegree
    · exact takeBig b a (eq.trans (mul_comm ..)) na cb
    exact Or.inl ⟨a,b,1,by simpa using eq,by omega,by omega,by simp⟩

theorem projected_factor89 {parents : Finset Surface} (geo : ∀ q ∈ parents, Parent q)
    {f H B : Equation} (pr : ProjectedProduct parents f) (eq : f=H*B)
    (ir : Irreducible H) (de : 30 ≤ H.natDegree) :
    ∃ q ∈ parents, ProjectedProduct {q} H ∧ Irreducible (H.map (algebraMap Seeds SeedField)) := by
  have hp := isPrimitive_of_dvd pr.primitive (show H∣f from ⟨B,eq⟩)
  have bp := isPrimitive_of_dvd pr.primitive (show B∣f from ⟨H,eq.trans (mul_comm ..)⟩)
  have dk := congrArg natDegree eq
  rw [natDegree_mul hp.ne_zero bp.ne_zero] at dk
  obtain ⟨q,hq,out⟩ : ∃ q ∈ parents, C B ∉ q.asIdeal := by
    by_contra! h
    have := natDegree_le_of_dvd (NativeOrdinateMass.divides_of_member pr h) bp.ne_zero
    omega
  have hit := pr.vanishes q hq
  rw [eq,map_mul] at hit
  have own := (q.isPrime.mem_or_mem hit).resolve_right out
  obtain ⟨A,ap,ai,_⟩ := irreducible_sheet89 (geo q hq)
  have div : A ∣ H := NativeOrdinateMass.divides_of_member ap
    (by intro r hr;rw [mem_singleton] at hr;subst r;exact own)
  have asso := ai.associated_of_dvd ir div
  have se : (H.map (algebraMap Seeds SeedField)).Separable := by
    apply pr.separable.of_dvd
    rw [eq,Polynomial.map_mul]
    exact dvd_mul_right .. 
  let := seedGCD89
  refine ⟨q,hq,⟨by omega,hp,se,?_,?_⟩,
    (hp.irreducible_iff_irreducible_map_fraction_map (K:=SeedField)).mp ir⟩
  · intro r hr
    rw [mem_singleton] at hr;subst r;exact own
  · intro Q k nz roots
    exact asso.pow_pow.dvd'.trans (ap.divides_leading Q k nz roots)

theorem lift_root89 {q : Surface} (geo : Parent q) {H : Equation}
    (pr : ProjectedProduct {q} H) (ir : Irreducible (H.map (algebraMap Seeds SeedField)))
    {z : Sep} (zero : aeval z (H.map (algebraMap Seeds SeedField)) = 0) :
    ∃ t : Sep, OnSeedFibre q (z:SeedClosure) (t:SeedClosure) := by
  obtain ⟨y,v,sh,hit⟩ := parent_witness (parents:={q}) (mem_singleton_self _) geo
  have asso := assoc_hit89 pr ir hit
  have he : minpoly SeedField (y:SeedClosure) = minpoly SeedField y :=
    minpoly.algHom_eq (IntermediateField.val (separableClosure SeedField SeedClosure))
      (fun _ _ h => Subtype.ext h) y
  rw [he] at asso
  have hz : aeval z (minpoly SeedField y) = 0 := by
    obtain ⟨p,hp⟩:=asso.dvd
    rw [hp,map_mul,zero,zero_mul]
  have conj := (isConjRoot_iff_aeval_eq_zero (Algebra.IsIntegral.isIntegral (R:=SeedField) y)).mpr hz
  obtain ⟨σ,actual⟩:=conj.symm.exists_algEquiv
  have ss : sheets {q} z (σ v) := actual ▸ stable {q} σ sh
  obtain ⟨r,rr,hr⟩ := (sheets_iff ..).mp ss
  rw [mem_singleton] at rr
  subst r
  exact ⟨σ v,hr⟩

private theorem on_eq89 {r : Surface} {y v : Sep}
    (hit : OnSeedFibre r (y:SeedClosure) (v:SeedClosure)) (D : Equation)
    (ok : C D ∈ r.asIdeal) : aeval y (D.map (algebraMap Seeds SeedField)) = 0 := by
  let emb := (separableClosure SeedField SeedClosure).val
  apply emb.injective
  change emb (aeval y (D.map (algebraMap Seeds SeedField))) = emb 0
  rw [map_zero,← aeval_algHom_apply emb y]
  rw [← hit,RingHom.mem_ker] at ok
  change (eval₂RingHom (eval₂RingHom seedGeneric (y:SeedClosure)) (v:SeedClosure)) (C D) = 0 at ok
  rw [coe_eval₂RingHom,eval₂_C,coe_eval₂RingHom] at ok
  rw [aeval_def,eval₂_map]
  exact ok

theorem control_pair89 {q : Surface} (geo : Parent q) {H R f : Equation}
    (pr : ProjectedProduct {q} H) (ir : Irreducible (H.map (algebraMap Seeds SeedField)))
    {parents : Finset Surface} (full : ProjectedProduct parents f) (eq : f=H*R)
    {G : Pade.Row SeedField} (N : Native G) (owner : N.poly ∈ q.asIdeal)
    (same : ∀ r ∈ parents, ∀ y v w : SeedClosure, OnSeedFibre q y v → OnSeedFibre r y w → v=w) :
    Pade.Controls (G.map (algebraMap SeedField Sep)) (sheets parents) (R.natDegree + G.graphDegree) := by
  intro s d hd
  rw [Pade.Row.degree_map]
  refine Nat.add_le_add_right ?_ _
  let R' := R.map (algebraMap Seeds SeedField)
  have rn := right_ne_zero_of_mul (eq ▸ full.primitive.ne_zero : H*R ≠ 0)
  have rn' : R' ≠ 0 := (map_ne_zero_iff (mapRingHom _) (map_injective _ (IsFractionRing.injective Seeds SeedField))).mpr rn
  have sub : s ⊆ (R'.aroots Sep).toFinset := by
    intro x hx
    obtain ⟨sh,miss⟩ := hd x hx
    obtain ⟨r,hr,tr⟩ := (sheets_iff ..).mp sh
    have root := on_eq89 tr _ (full.vanishes r hr)
    rw [eq,Polynomial.map_mul,map_mul] at root
    apply Multiset.mem_toFinset.mpr
    refine mem_aroots.mpr ⟨rn', (mul_eq_zero.mp root).resolve_left ?_⟩
    intro zh
    obtain ⟨t,th⟩ := lift_root89 geo pr ir zh
    have tv := same r hr _ _ _ th tr
    have onset := (NativeGraphMarks.owner_iff N th).mp owner
    apply miss
    apply sub_eq_zero.mpr
    let emb := (separableClosure SeedField SeedClosure).val
    apply emb.injective
    simp only [Pade.Row.map,map_mul,Polynomial.eval_map]
    change emb (aeval x G.a)*emb (d x) = emb (aeval x G.b)
    rw [← aeval_algHom_apply,← aeval_algHom_apply]
    rw [tv] at onset
    simp only [Pade.Row.map,Polynomial.eval_map] at onset
    exact onset
  refine (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ?_)
  exact (card_roots' _).trans (natDegree_map_le.trans (natDegree_map_le (p:=R)))

end
end Research6966.AxisWitness89
