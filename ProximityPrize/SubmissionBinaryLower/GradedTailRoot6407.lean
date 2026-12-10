import ProximityPrize.SubmissionBinaryLower.FibreSlice
import ProximityPrize.SubmissionBinaryLower.ScalarSecant6407
import ProximityPrize.SubmissionBinaryLower.WeightedResultant
import ProximityPrize.SubmissionBinaryLower.Binary6407Hybrid12
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.MixedDegree
import ProximityPrize.SubmissionBinaryLower.ExceptionalQuartic
set_option Elab.async false

-- merged module LabelFibre6407
section Merged_LabelFibre6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407LabelFibre

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6402FibreSlice P64LineOrder BCHKSSubstitutionVanish
open B6407HybridP64 (linePow eval_linePow)
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def exceptional {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : Prop :=
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)=0

noncomputable def leading {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : K[X] :=
  (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).leadingCoeff

private theorem lower {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (j : ℕ)
    (small : j<2*f.k i-1) :
    (ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)).coeff j=0 ∧
      (ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 1)).coeff j=0 := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  have h := biOrdGE_sf0_sf1_of_twOrdGE (by decide : 0<wY) x y f.fc (f.ord i)
  rw [←f.eq] at h
  rw [ordinate_coeff,ordinate_coeff]
  exact ⟨h.1 0 j (by simpa using small),h.2 0 j (by simpa using small)⟩

theorem order_three_exceptional {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I)
    (three : f.k i=3) : exceptional f i := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  let g := ordinateHom x y (f.F.coeff 1)
  have degree : g.natDegree≤4 := by
    change (taylor y (evalXAt (f.F.coeff 1) x)).natDegree≤4
    rw [natDegree_taylor]
    exact natDegree_map_le.trans f.quartic.le
  have zg : g=0 := by
    apply Polynomial.ext
    intro j
    rw [coeff_zero]
    by_cases small : j<5
    · exact (lower f i j (by simpa [three] using small)).2
    · exact coeff_eq_zero_of_natDegree_lt (degree.trans_lt (by omega))
  exact (taylor_eq_zero _ _).mp zg

theorem leading_ne {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I)
    (exception : exceptional f i) : leading f i≠0 := by
  have h := nonzero_slice (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
    f.F f.irreducible f.slope exception
  apply leadingCoeff_ne_zero.mpr
  exact fun z => h ((taylor_eq_zero _ _).mpr z)

theorem leading_seed_cap {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤H) (i : I) : (leading f i).natDegree≤H := by
  let x := BinaryIRSProfile.domain i
  let g := evalXAt (f.F.coeff 0) x
  let b := (f.F.coeff 0).coeff g.natDegree
  change g.leadingCoeff.natDegree≤H
  rw [←coeff_natDegree,show g.coeff g.natDegree=Polynomial.eval (C x) b by
    unfold g at ⊢
    simp only [evalXAt,coeff_map,Polynomial.coe_evalRingHom]
    rfl]
  rw [b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  have hp : ((C x : K[X])^j).natDegree=0 := by rw [←map_pow,natDegree_C]
  rw [hp,add_zero]
  by_cases n : b.coeff j=0
  · simp [n]
  exact ((mixed_le_iff q H f.F).mp height 0 g.natDegree j n).trans' (Nat.le_add_right _ _)

private theorem map_fibre {E : Type*} [Field E] (g : BiPoly (Polynomial E)) (x z : E) :
    (evalXAt g x).map (evalRingHom z)=(specializeZ g z).map (evalRingHom x) := by
  apply Polynomial.ext
  intro j
  simpa only [evalXAt,specializeZ,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
    Polynomial.coe_evalRingHom,eval_C] using
    (Polynomial.eval_map_apply (p:=g.coeff j) (evalRingHom z) (C x)).symm

private theorem slope_cap (F : ContactPoly (Polynomial K)) (z : K) :
    (evalZContact F z).natDegree≤F.natDegree := natDegree_map_le

private theorem root_shift {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I)
    (exception : exceptional f i) (z : K) (P : K[X])
    (van : evalContact (evalZContact f.F z) P=0) :
    (((ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)).map (evalRingHom z))).eval
      (P.eval (BinaryIRSProfile.domain i)-(linePow u₀ u₁ q i).eval z)=0 := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  let F := evalZContact f.F z
  have deg : F.natDegree≤1 := (slope_cap f.F z).trans f.slope.le
  have h := congrArg (Polynomial.eval x) ((B6407ScalarSecant.eval_linear F deg P).symm.trans van)
  have coeff (j : ℕ) : F.coeff j=specializeZ (f.F.coeff j) z := by
    simp only [F,evalZContact,specializeZ,coeff_map,Polynomial.coe_mapRingHom]
  have ev (j : ℕ) : ((F.coeff j).eval P).eval x=
      ((evalXAt (f.F.coeff j) x).map (evalRingHom z)).eval (P.eval x) := by
    rw [map_fibre,←coeff]
    exact (Polynomial.eval_map_apply (p:=F.coeff j) (evalRingHom x) P).symm
  rw [eval_add,eval_mul,eval_zero,ev 0,ev 1] at h
  have ex : evalXAt (f.F.coeff 1) x=0 := exception
  rw [ex,Polynomial.map_zero,eval_zero,zero_mul,add_zero] at h
  change ((taylor y (evalXAt (f.F.coeff 0) x)).map (evalRingHom z)).eval (P.eval x-y.eval z)=0
  simpa only [map_taylor,Polynomial.coe_evalRingHom,taylor_eval_sub] using h

theorem tail_data {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I)
    (exception : exceptional f i) :
    ∃ T : Polynomial K[X], T.natDegree≤5-(2*f.k i-1) ∧ T.leadingCoeff=leading f i ∧
      ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)
        =X^(2*f.k i-1)*T := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  let g := ordinateHom x y (f.F.coeff 0)
  let n := 2*f.k i-1
  have nz : g≠0 := nonzero_slice x y f.F f.irreducible f.slope exception
  have gd : g.natDegree≤5 := by
    change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree≤5
    rw [natDegree_taylor]
    exact natDegree_map_le.trans (f.degree 0)
  have div : X^n∣g := by
    rw [X_pow_dvd_iff]
    exact fun j small => (lower f i j small).1
  obtain ⟨T,eq⟩ := div
  have nn : T≠0 := by intro e; exact nz (by rw [eq,e,mul_zero])
  have td : T.natDegree≤5-n := by
    have d := natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) nn
    rw [←eq,natDegree_X_pow] at d
    omega
  have gl : g.leadingCoeff=leading f i := leadingCoeff_taylor _ _
  have tL : T.leadingCoeff=leading f i := by
    rw [eq,leadingCoeff_mul,leadingCoeff_X_pow,one_mul] at gl
    exact gl
  exact ⟨T,td,tL,eq⟩

theorem tail_seed_cap {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q) (i : I)
    (height : mixed q f.F≤H) (exception : exceptional f i) (T : Polynomial K[X])
    (tail : ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)
      =X^(2*f.k i-1)*T) (j : ℕ) : (T.coeff j).natDegree≤H := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  let g := ordinateHom x y (f.F.coeff 0)
  let n := 2*f.k i-1
  have eq : g=X^n*T := tail
  have zero : ordinateHom x y (f.F.coeff 1)=0 := by
    change taylor y (evalXAt (f.F.coeff 1) x)=0
    have hz : evalXAt (f.F.coeff 1) x=0 := exception
    rw [hz,map_zero]
  have ep : (B6402PrimarySystem.localized x y f.fc).coeff 0=g.map Polynomial.C := by
    rw [localized_slice,←f.eq,linear_slice x y f.F f.slope.le,zero,Polynomial.map_zero,zero_mul,add_zero]
  have support := B6402LocalInput.factor_series (by decide : 0<wY) x y
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q i) f.fc f.F f.eq height f.degree 0
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro a high
  by_contra hn
  have h3 : P64Found.c3 ((B6402PrimarySystem.localized x y f.fc).coeff 0) 0 (j+n) a≠0 := by
    rw [ep,P64Found.c3,coeff_map,coeff_C_zero,eq,coeff_X_pow_mul',
      if_pos (by omega : n≤j+n),Nat.add_sub_cancel]
    exact hn
  have sz := support.seed 0 (j+n) a h3
  simp only [one_mul,zero_mul,zero_add] at sz
  omega

/-- Outside roots of the nonzero leading fibre coefficient, specialization
gives a nonzero ordinate equation of degree at most 5 minus the local power. -/
theorem ordinate_alternative {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I)
    (exception : exceptional f i) :
    ∃ T : Polynomial K[X], T.natDegree≤5-(2*f.k i-1) ∧ T.leadingCoeff=leading f i ∧
      ordinateHom (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (f.F.coeff 0)=X^(2*f.k i-1)*T ∧
      ∀ z : K, (leading f i).eval z≠0 →
        (T.map (evalRingHom z))≠0 ∧
        ∀ P : K[X],evalContact (evalZContact f.F z) P=0 →
          P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i ∨
          (T.map (evalRingHom z)).eval (P.eval (BinaryIRSProfile.domain i)-(u₀ i+z^q*u₁ i))=0 := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  let g := ordinateHom x y (f.F.coeff 0)
  obtain ⟨T,td,tL,eq⟩ := tail_data f i exception
  refine ⟨T,td,tL,eq,?_⟩
  intro z zne
  have tz : T.map (evalRingHom z)≠0 := by
    intro e
    have h := congrArg (fun p : K[X] => p.coeff T.natDegree) e
    rw [coeff_map,coeff_natDegree,coeff_zero,Polynomial.coe_evalRingHom,tL] at h
    exact zne h
  refine ⟨tz,?_⟩
  intro P hp
  by_cases fit : P.eval x=y.eval z
  · exact Or.inl (by simpa only [y,eval_linePow] using fit)
  · right
    have root := root_shift f i exception z P hp
    change (g.map (evalRingHom z)).eval (P.eval x-y.eval z)=0 at root
    rw [show g=X^(2*f.k i-1)*T from eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,eval_mul,eval_pow,eval_X] at root
    exact (by
      simpa only [y,eval_linePow] using
        (mul_eq_zero.mp root).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr fit)))

theorem order_three_fits {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I)
    (three : f.k i=3) (z : K) (good : (leading f i).eval z≠0)
    (P : K[X]) (root : evalContact (evalZContact f.F z) P=0) :
    P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i := by
  obtain ⟨T,td,_,_,holds⟩ := ordinate_alternative f i (order_three_exceptional f i three)
  obtain ⟨nz,alt⟩ := holds z good
  rcases alt P root with ok|bad
  · exact ok
  have d : (T.map (evalRingHom z)).natDegree=0 := Nat.eq_zero_of_le_zero
    (natDegree_map_le.trans (by simpa [three] using td))
  have identity := eq_C_of_natDegree_eq_zero d
  rw [identity,eval_C] at bad
  exact False.elim (nz (by rw [identity,bad,Polynomial.C_0]))

theorem seed_union_bound {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤H) (sites : Finset I) (ex : ∀ i∈sites,exceptional f i)
    (labels : Finset K) :
    (sites.biUnion fun i => labels.filter fun z => (leading f i).eval z=0).card≤sites.card*H := by
  classical
  calc
    _ ≤ ∑ i∈sites,(labels.filter fun z => (leading f i).eval z=0).card := Finset.card_biUnion_le
    _ ≤ ∑ _i∈sites,H := by
      apply Finset.sum_le_sum
      intro i hi
      have sub : (labels.filter fun z => (leading f i).eval z=0)⊆(leading f i).roots.toFinset := by
        intro z hz
        exact Multiset.mem_toFinset.mpr ((mem_roots (leading_ne f i (ex i hi))).mpr (Finset.mem_filter.mp hz).2)
      exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (leading_seed_cap f height i)))
    _ = _ := by simp

end ProximityPrize.SubmissionBinaryLower.B6407LabelFibre

end Merged_LabelFibre6407

-- merged module GradedTailRoot6407
section Merged_GradedTailRoot6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedTailRoot

open Polynomial B6401ContactKerD BCHKSSubstitutionVanish
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X

/-- The spatial jet condition at a tail site implies a power of the spatial
parameter divides the substituted polynomial. The coefficient ring can
include the ordinate and the seed. -/
theorem local_tail_root {A R : Type*} [CommSemiring A] [CommSemiring R]
    (Q : Polynomial A) (phi : A→+*R) (x : R) (tail : A) (s : ℕ)
    (root : x∣phi tail) (jet : ∀ l<s,tail^(s-l)∣Q.coeff l) :
    x^s∣Q.eval₂ phi x := by
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self Q.natDegree)]
  apply Finset.dvd_sum
  intro l _
  by_cases low : l<s
  · have c : x^(s-l)∣phi (Q.coeff l) := by
      apply (pow_dvd_pow_of_dvd root _).trans
      simpa only [map_pow] using _root_.map_dvd phi (jet l low)
    have m := mul_dvd_mul c (dvd_refl (x^l))
    rw [←pow_add,show s-l+l=s by omega] at m
    exact m
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_of_not_gt low)) _

private theorem swapped_eval {K : Type*} [Field K] (G : BiPoly (Polynomial K))
    (z : K) (P : K[X]) :
    (Polynomial.Bivariate.swap G).eval₂
        (eval₂RingHom (Polynomial.C.comp (evalRingHom z)) P) X = triEval G z P := by
  induction G using Polynomial.induction_on' with
  | add p q pih qih =>
    rw [map_add,eval₂_add,pih,qih]
    simp [triEval]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add a b ah bh =>
      rw [map_add, map_add, eval₂_add,ah,bh]
      simp [triEval]
    | monomial i a =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [triEval,specializeZ,Polynomial.map_monomial,Polynomial.coe_mapRingHom,
        Polynomial.eval_monomial,Polynomial.eval₂_monomial,Polynomial.coe_eval₂RingHom,RingHom.comp_apply]
      rw [←C_mul_X_pow_eq_monomial]
      ac_rfl

/-- Tail divisibility of the translated spatial jets gives the desired
root multiplicity under specialization and substitution. -/
theorem root_of_shifted_tail {K : Type*} [Field K] (G : BiPoly (Polynomial K)) (x z : K)
    (y P : K[X]) (T : Polynomial K[X]) (s : ℕ)
    (root : (T.map (evalRingHom z)).eval (P.eval x-y.eval z)=0)
    (jet : ∀ l<s,T^(s-l)∣(Polynomial.Bivariate.swap (P64LineOrder.lineShift G x y)).coeff l) :
    (X-C x)^s∣triEval G z P := by
  let V := P.comp (X+C x)-C (y.eval z)
  let phi : Polynomial K[X]→+*K[X] := eval₂RingHom (Polynomial.C.comp (evalRingHom z)) V
  have rt : (X : K[X])∣phi T := by
    apply Polynomial.X_dvd_iff.mpr
    have ep : phi T=((T.map (evalRingHom z)).map Polynomial.C).eval V := by
      dsimp only [phi]
      rw [Polynomial.coe_eval₂RingHom,eval₂_eq_eval_map,map_map]
    rw [ep,coeff_zero_eq_eval_zero]
    have ev := Polynomial.eval_map_apply (p:=(T.map (evalRingHom z)).map
      (Polynomial.C : K→+*K[X])) (evalRingHom (0:K)) V
    have mm : (((T.map (evalRingHom z)).map (Polynomial.C : K→+*K[X])).map (evalRingHom 0)) =
        (T.map (evalRingHom z)) := by
      have e : (evalRingHom (0:K)).comp (Polynomial.C : K→+*K[X])=RingHom.id K := by ext a; simp
      rw [map_map,e,Polynomial.map_id]
    rw [mm,Polynomial.coe_evalRingHom] at ev
    rw [←ev]
    simpa only [V,eval_sub,eval_comp,eval_add,eval_X,eval_C,zero_add] using root
  have h := local_tail_root (Polynomial.Bivariate.swap (P64LineOrder.lineShift G x y)) phi X T s rt jet
  have hs : (X : K[X])^s∣triEval (P64LineOrder.lineShift G x y) z V :=
    (swapped_eval (P64LineOrder.lineShift G x y) z V) ▸ h
  have eq := specializeZ_shift G (C x) y z
  rw [eval_C] at eq
  have comp_eq := comp_eval_eq_shift_eval_tail (specializeZ G z) P x (y.eval z)
  rw [←eq] at comp_eq
  have comp : (triEval G z P).comp (X+C x)=triEval (P64LineOrder.lineShift G x y) z V := comp_eq
  rw [←comp] at hs
  let ψ : K[X]→+*K[X] := compRingHom (X-C x)
  have d := _root_.map_dvd ψ hs
  change (X^s).comp (X-C x)∣((triEval G z P).comp (X+C x)).comp (X-C x) at d
  simpa only [pow_comp,X_comp,comp_assoc,add_comp,C_comp,sub_add_cancel,comp_X] using d

private theorem sum_on {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (a : ℕ) :
    (∑ i : I,if i∈S then a else 0)=S.card*a := by
  rw [←Finset.sum_filter,show Finset.univ.filter (·∈S)=S by ext i; simp,Finset.sum_const]
  simp

/-- An interpolant with ordinary multiplicity at fits and tail multiplicity
at the other exceptional sites captures every witness at the specified load. -/
theorem capture {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (x : I↪K) (y : I→K[X]) (G : BiPoly (Polynomial K)) (z : K) (P : K[X])
    (m s W : ℕ) (fit tailSites forcedSites : Finset I) (forced : forcedSites⊆fit)
    (tails : I→Polynomial K[X])
    (agreement : ∀ i∈fit,P.eval (x i)=(y i).eval z)
    (ord : ∀ i, P64LineOrder.OrdGE G (x i) (y i)
      (m+(if i∈tailSites then s else 0)+(if i∈forcedSites then 3*s else 0)))
    (jets : ∀ i∈tailSites,∀ l<s,(tails i)^(s-l)∣
      (Polynomial.Bivariate.swap (P64LineOrder.lineShift G (x i) (y i))).coeff l)
    (miss : ∀ i∈tailSites,i∉fit →
      ((tails i).map (evalRingHom z)).eval (P.eval (x i)-(y i).eval z)=0)
    (degree : (triEval G z P).natDegree≤W)
    (load : W<m*fit.card+s*(tailSites.card+3*forcedSites.card)) :
    triEval G z P=0 := by
  classical
  by_contra ne
  let power (i : I) := (if i∈fit then m else 0)+(if i∈tailSites then s else 0)+
    (if i∈forcedSites then 3*s else 0)
  have div (i : I) (_ : i∈(Finset.univ : Finset I)) : (X-C (x i))^(power i)∣triEval G z P := by
    by_cases h : i∈fit
    · have r := P64LineOrder.le_rootMultiplicity_triEval G (x i) z (y i) P _
        (ord i) (agreement i h) ne
      apply (le_rootMultiplicity_iff (p:=triEval G z P) ne).mp
      change power i≤(triEval G z P).rootMultiplicity (x i)
      rw [show power i=m+(if i∈tailSites then s else 0)+(if i∈forcedSites then 3*s else 0) by
        simp only [power,ite_eq_left h]]
      exact r
    have hf : i∉forcedSites := fun f => h (forced f)
    by_cases t : i∈tailSites
    · simpa only [power,ite_eq_right h,ite_eq_right hf,ite_eq_left t,zero_add,add_zero] using
        root_of_shifted_tail G (x i) z (y i) P (tails i) s (miss i t h) (jets i t)
    · simp only [power,ite_eq_right h,ite_eq_right hf,ite_eq_right t,zero_add,pow_zero,one_dvd]
  have cap := (B6407Table4Common.sum_ord_le_natDegree_of_dvd Finset.univ x x.injective
    (triEval G z P) ne power div).trans degree
  have tall : (∑ i : I,power i)=m*fit.card+s*(tailSites.card+3*forcedSites.card) := by
    simp only [power,Finset.sum_add_distrib,sum_on]
    ring
  rw [tall] at cap
  exact (not_le_of_gt load) cap

end ProximityPrize.SubmissionBinaryLower.B6407GradedTailRoot

end Merged_GradedTailRoot6407
