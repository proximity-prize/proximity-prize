import ProximityPrize.SubmissionLower.Rank80
import ProximityPrize.SubmissionLower.Cheap80

section MergedTight80
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tight80
noncomputable section
open Polynomial Finset
open K1_14 (Jet Shape seedHasse)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active dual orderOn RowCaps sectionDegree FixedPart fixedOn)
open K1_14_2_2_3 (shiftedWord)
open K1_14_2_6_2 (seedIndex seed_iter coordDeriv)
open K1_14_2_4_2 (factorial_ne_zero)
open K1_14_2_2_4 (pairCap)
open Lower6960 DifferentialContact
open P1_7_4_1
open K1_14 (FX L)
open UniqueFactorizationMonoid
open scoped Classical
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
private def divisible (V : Submodule FX Jet) (G : Jet) : Submodule FX V where
  carrier := {Q | G ∣ (Q : Jet)}
  zero_mem' := dvd_zero G
  add_mem' := fun hP hQ => dvd_add hP hQ
  smul_mem' a := by
    rintro Q ⟨R, hR⟩
    exact ⟨a • R, by
      change a • (Q : Jet) = G * (a • R)
      rw [hR, mul_smul_comm]⟩
theorem choose_proper (P : Jet) (hP : P ≠ 0) (V : Submodule FX Jet)
    (hn : ∃ Q ∈ V, Q ≠ 0)
    (hproper : ∀ G : Jet, Irreducible G → G ∣ P → 
      ∃ Q ∈ V, ¬ G ∣ Q) :
    ∃ Q ∈ V, Q ≠ 0 ∧
      ∀ G : Jet, Irreducible G → G ∣ P → ¬ G ∣ Q := by
  classical
  let : Infinite FX := Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) FX)
  let I := {H : Jet // H ∈ factors P}
  let : Finite I := Set.finite_coe_iff.mpr (factors P).finite_toSet
  let tests : Option I → Submodule FX V := fun k =>
    match k with
    | none => ⊥
    | some H =>
      if ∃ G : Jet, Irreducible G ∧ G ∣ P ∧ 
          Associated G H.val then divisible V H.val else ⊥
  have bot_proper : (⊥ : Submodule FX V) ≠ ⊤ := by
    obtain ⟨Q, hQ, hnQ⟩ := hn
    intro heq
    have hmem : (⟨Q, hQ⟩ : V) ∈ (⊥ : Submodule FX V) := heq ▸ Submodule.mem_top
    exact hnQ (congrArg Subtype.val ((Submodule.mem_bot FX).mp hmem))
  have ht : ∀ k, tests k ≠ ⊤ := by
    intro k
    cases k with
    | none => exact bot_proper
    | some H =>
      change (if _ then divisible V H.val else ⊥) ≠ ⊤
      split_ifs with h
      · obtain ⟨G, hi, hd, ha⟩ := h
        obtain ⟨Q, hQ, hnQ⟩ := hproper G hi hd
        intro heq
        have hmem : (⟨Q, hQ⟩ : V) ∈ divisible V H.val := heq ▸ Submodule.mem_top
        exact hnQ (ha.dvd.trans (show H.val ∣ Q from hmem))
      · exact bot_proper
  obtain ⟨Q, hQ⟩ :=
    Submodule.exists_forall_notMem_of_forall_ne_top (K := FX) (M := V) tests ht
  refine ⟨Q.val, Q.property, ?_, ?_⟩
  · intro hz
    exact hQ none ((Submodule.mem_bot FX).mpr (Subtype.ext hz))
  · intro G hi hd hdiv
    obtain ⟨H, hH, ha⟩ := exists_mem_factors_of_dvd hP hi hd
    let k : I := ⟨H, hH⟩
    apply hQ (some k)
    change Q ∈ (if _ then divisible V H else ⊥)
    rw [ite_eq_left ⟨G, hi, hd, ha⟩]
    exact ha.symm.dvd.trans hdiv

theorem splitRow {I : Ideal Ambient} (act : Active I) (P : Jet) (nz : P ≠ 0) :
    ∃ R S : Jet, P = S * R ∧ toJet S ∉ I ∧
      ∀ G : Jet, Irreducible G → G ∣ R → toJet G ∈ I := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (nz rfl).elim
  | h₂ u hu =>
    refine ⟨1,u,(mul_one _).symm,fun h => act.prime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h (hu.map toJet)),?_⟩
    exact fun G irr d => (irr.not_isUnit (isUnit_of_dvd_one d)).elim
  | h₃ P f np pf ih =>
    obtain ⟨R,S,eq,out,h⟩ := ih np
    by_cases mem : toJet f ∈ I
    · refine ⟨f * R,S,by rw [eq,mul_left_comm],out,?_⟩
      intro G irr d
      rcases irr.prime.dvd_or_dvd d with div | div
      · exact I.mem_of_dvd (map_dvd toJet (irr.associated_of_dvd pf.irreducible div).dvd') mem
      · exact h G irr div
    · refine ⟨R,f*S,by rw [eq,mul_assoc],?_,h⟩
      rw [map_mul]
      exact fun hf => (act.prime.mem_or_mem hf).elim mem out

theorem orderMul {I : Ideal Ambient} {P : Jet} {n : ℕ} (a : Jet) (h : orderOn I P n) :
    orderOn I (a * P) n := by
  obtain ⟨x,hx,mem⟩ := h
  refine ⟨x,hx,?_⟩
  rw [map_mul,mul_left_comm]
  exact Ideal.mul_mem_left _ _ mem

theorem orderAdd {I : Ideal Ambient} (act : Active I) {P Q : Jet} {n : ℕ}
    (p : orderOn I P n) (q : orderOn I Q n) : orderOn I (P + Q) n := by
  obtain ⟨x,hx,m⟩ := p
  obtain ⟨y,hy,l⟩ := q
  refine ⟨x*y, fun h => (act.prime.mem_or_mem h).elim hx hy, ?_⟩
  rw [map_add,mul_add,mul_assoc,mul_assoc,mul_left_comm x y (toJet P)]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ m) (Ideal.mul_mem_left _ _ l)

def space {I : Ideal Ambient} (act : Active I) (s : Shape) (n : ℕ) : Submodule FX Jet where
  carrier := {Q | RowCaps Q s ∧ orderOn I Q n}
  zero_mem' := ⟨by intro i j; simp,1,fun h => act.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one),by simp⟩
  add_mem' := by
    intro P Q hp hq
    refine ⟨?_,orderAdd act hp.2 hq.2⟩
    intro j k h
    rw [coeff_add,coeff_add] at h ⊢
    by_cases p : (P.coeff j).coeff k = 0
    · rw [p,zero_add] at h ⊢; exact hq.1 j k h
    by_cases q : (Q.coeff j).coeff k = 0
    · rw [q,add_zero] at h ⊢; exact hp.1 j k h
    obtain ⟨a,b,c⟩ := hp.1 j k p
    exact ⟨a,b,(MvPolynomial.totalDegree_add ..).trans (max_le c (hq.1 j k q).2.2)⟩
  smul_mem' := by
    intro a P hp
    constructor
    · intro j k h
      rw [Polynomial.coeff_smul,Polynomial.coeff_smul] at h ⊢
      have nz : (P.coeff j).coeff k ≠ 0 := fun e => h (by rw [e,smul_zero])
      obtain ⟨b,c,d⟩ := hp.1 j k nz
      exact ⟨b,c,(MvPolynomial.totalDegree_smul_le a _).trans d⟩
    · rw [Algebra.smul_def]; exact orderMul _ hp.2

def wt (I : Ideal Ambient) (n : ℕ) : ℕ := if dual I then n^2 else n

theorem small_or_pair {I : Ideal Ambient} (act : Active I) {P : Jet} {s : Shape}
    (nz : P ≠ 0) (cap : RowCaps P s) (jb : s.J ≤ s.B) (small : s.U < K1.p)
    (A : FixedPart P s) (clean : ¬ fixedOn A.equation I)
    {e r : ℕ} (er : e ≤ r) (rs : r < K1.p) (nat : Native I (r+1) P) :
    (∃ f : Jet, Irreducible f ∧ toJet f ∈ I ∧
      ∀ j, (e+1)*factorDegree f j ≤ P1_7_4.degreeVector s j) ∨
    (∀ k, wt I (r-e+1) * sectionDegree I k ≤ pairCap s s k) := by
  obtain ⟨R,S,eq,out,inside⟩ := splitRow act P nz
  have nr : R ≠ 0 := fun h => nz (by rw [eq,h,mul_zero])
  have cr := K1_14_2_2_2_1.divisor_caps nz cap (show R ∣ P from ⟨S,eq.trans (mul_comm ..)⟩)
  have native : Native I (r+1) R :=
    native_strip act.prime _ out (eq ▸ nat)
  by_cases low : ∃ f : Jet, Irreducible f ∧ toJet f ∈ I ∧
      ∀ j, (e+1)*factorDegree f j ≤ P1_7_4.degreeVector s j
  · exact Or.inl low
  right
  have rr : R ∈ space act s (r-e+1) :=
    ⟨cr,Rank80.order_all act cr small (by omega) (fun w hw => native w (by omega))⟩
  obtain ⟨Q, hQ, nq, avoid⟩ := choose_proper R nr (space act s (r-e+1)) ⟨R,rr,nr⟩ (by
    intro G irr div
    have mem := inside G irr div
    have seed : UsesSeed G := by
      by_contra hn
      obtain ⟨g, hg⟩ := K1_14_3R.fixed_of_no_seed G hn
      have dg := div.trans (show R ∣ P from ⟨S,eq.trans (mul_comm ..)⟩)
      rw [A.factorization] at dg
      rcases irr.prime.dvd_or_dvd dg with dl | dr
      · exact clean (I.mem_of_dvd (map_dvd toJet dl) mem)
      · rw [←hg] at irr dr
        exact A.stripped g irr dr
    by_contra none
    have leaves (i : Fin 2) (a : ℕ) (ha : a ≤ e) : G ∣ seedHasse i a R := by
      by_contra nd
      have cc := P1_7_4_1_2.proof s R cr i a
      exact none ⟨_, ⟨cc,Rank80.order_all act cc small (by omega)
        (fun w hw => Cheap80.lowered act rs native i a (by omega) w (by omega))⟩, nd⟩
    have pw := hasse_power irr seed nr cr small leaves
    apply low
    refine ⟨G,irr,mem,?_⟩
    intro j
    have h := (factorDegree_dvd nr pw j).trans ((caps_iff R s).mp cr j)
    rwa [factorDegree_pow irr.ne_zero] at h)
  have prop : K1_14_3_2.ProperPair R Q := ⟨nr,nq,avoid⟩
  intro k
  have pos : 0 < wt I (r-e+1) := by unfold wt;split <;> positivity
  have bound := P1_7_4_2.sections R Q s s {I} k _ nr nq
    (K1_14_2_2R.toJet_relPrime_of_properPair prop) jb jb cr hQ.1 pos (by
      intro J mem
      obtain rfl := Finset.mem_singleton.mp mem
      refine ⟨act,fun _ => ?_⟩
      simpa only [wt] using K1_14_2_2_4_4.proof R Q _ act (r-e+1) (Nat.succ_pos _) rr.2 hQ.2)
  simpa only [K1_14_2_2.mass,Finset.sum_singleton] using bound
end
end Tight80

end MergedTight80

section MergedGather80
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Tight80
noncomputable section
open Polynomial Finset
open K1_14 (Jet Shape seedHasse)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active dual orderOn RowCaps sectionDegree FixedPart fixedOn)
open K1_14_2_2_3 (shiftedWord)
open K1_14_2_6_2 (seedIndex seed_iter coordDeriv)
open K1_14_2_4_2 (factorial_ne_zero)
open K1_14_2_2_4 (pairCap)
open Lower6960 DifferentialContact
open P1_7_4_1
open K1_14 (FX L)
open UniqueFactorizationMonoid
open scoped Classical
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open IsLocalRing K1_14_2_2_4_4
open K1_14_2_2 (mass)
open scoped ENat

/-- A single high-order row can be paired with any linear system without
a common component. Only the second row needs order one. -/
theorem gather {s t : Shape} {P : Jet} {n : ℕ} (pos : 0 < n)
    (pn : P ≠ 0) (pc : RowCaps P s) (js : s.J ≤ s.B) (jt : t.J ≤ t.B)
    {S : Finset (Ideal Ambient)}
    (live : ∀ I ∈ S, Active I ∧ dual I ∧ orderOn I P n)
    (proper : ∀ G : Jet, Irreducible G → G ∣ P →
      ∃ Q : Jet, RowCaps Q t ∧ (∀ I ∈ S, toJet Q ∈ I) ∧ ¬ G ∣ Q)
    (one : ∃ Q : Jet, RowCaps Q t ∧ (∀ I ∈ S, toJet Q ∈ I) ∧ Q ≠ 0) :
    ∀ k, n * mass S k ≤ pairCap s t k := by
  let V : Submodule FX Jet := {
    carrier := {Q | RowCaps Q t ∧ ∀ I ∈ S, toJet Q ∈ I}
    zero_mem' := ⟨by intro i j; simp, by intro I _;simp⟩
    add_mem' := by
      intro P Q hp hq
      refine ⟨?_,fun I hi => by rw [map_add]; exact I.add_mem (hp.2 I hi) (hq.2 I hi)⟩
      intro j k h
      rw [coeff_add, coeff_add] at h ⊢
      by_cases p : (P.coeff j).coeff k = 0
      · rw [p,zero_add] at h ⊢; exact hq.1 j k h
      by_cases q : (Q.coeff j).coeff k = 0
      · rw [q,add_zero] at h ⊢; exact hp.1 j k h
      obtain ⟨a,b,c⟩ := hp.1 j k p
      exact ⟨a,b,(MvPolynomial.totalDegree_add ..).trans (max_le c (hq.1 j k q).2.2)⟩
    smul_mem' := by
      intro a P hp
      constructor
      · intro j k h
        rw [Polynomial.coeff_smul,Polynomial.coeff_smul] at h ⊢
        have nz : (P.coeff j).coeff k ≠ 0 := fun e => h (by rw [e,smul_zero])
        obtain ⟨b,c,d⟩ := hp.1 j k nz
        exact ⟨b,c,(MvPolynomial.totalDegree_smul_le a _).trans d⟩
      · intro I hi
        rw [Algebra.smul_def, map_mul]
        exact I.mul_mem_left _ (hp.2 I hi)
  }
  obtain ⟨Q, ⟨qc, onQ⟩, qn, avoid⟩ := choose_proper P pn V
    (by obtain ⟨Q,h,u,v⟩ := one;exact ⟨Q,⟨h,u⟩,v⟩)
    (by intro G h d;obtain ⟨Q,a,b,c⟩ := proper G h d; exact ⟨Q,⟨a,b⟩,c⟩)
  have pr : K1_14_3_2.ProperPair P Q := ⟨pn,qn,avoid⟩
  intro k
  refine P1_7_4_2.sections P Q s t S k n pn qn
    (K1_14_2_2R.toJet_relPrime_of_properPair pr) js jt pc qc pos ?_
  intro I hi
  obtain ⟨act,du,ord⟩ := live I hi
  refine ⟨act,fun _ => ?_⟩
  let : I.IsPrime := act.prime
  let R := Localization.AtPrime I
  let φ := algebraMap Ambient R
  have hdim : ringKrullDim R = 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height I R, active_height act]
    rfl
  change (↑n : ℕ∞) ≤
    Module.length R (R ⧸ ((Ideal.span {toJet P, toJet Q}).map φ : Submodule R R))
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  have hX : φ (toJet Q) ∈ maximalIdeal R :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R I _).mpr (onQ I hi)
  have hM : 1 < (maximalIdeal R).height := by
    have h := maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hdim] at h
    have he : (maximalIdeal R).height = 2 := WithBot.coe_injective h
    rw [he]
    decide
  rw [orderOn,ite_eq_left du] at ord
  have hp := local_mem_of_order ord
  simp only [Ideal.map_bot, sup_bot_eq] at hp
  exact linear_length hX hM (Submodule.mem_sup_left hp)
    (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))

end
end Tight80
#print axioms Tight80.gather

end MergedGather80
