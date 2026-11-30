import ProximityPrize.SubmissionBinaryLower.PrefixUniformGeometry6407
import ProximityPrize.SubmissionBinaryLower.ExteriorNativeGeometry6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6402HardFactor B6402PrimarySystem
open B6401FactorBound (cLiftZ evalZContact_cLiftZ)
open B6407HybridP64 (A linePow)
open B6401PointSurplus (twOrdGE_evalZLocal_sum evalZContact_sum_kerD)
open B6407Table4Common B6407MixedRegular
open B6407HardScalarResidual (fits)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

theorem native_irred (F : ContactPoly K) (h : Irreducible (constLift F)) :
    Irreducible F := by
  constructor
  · intro hu
    exact h.not_isUnit (hu.map constLift)
  · intro a b e
    have ee := congrArg constLift e
    rw [map_mul] at ee
    rcases h.isUnit_or_isUnit ee with ha | hb
    · left
      have H := ha.map (mapCPoly (evalRingHom (0:K)))
      change IsUnit (evalZContact (constLift a) 0) at H
      rwa [constLift_spec] at H
    · right
      have H := hb.map (mapCPoly (evalRingHom (0:K)))
      change IsUnit (evalZContact (constLift b) 0) at H
      rwa [constLift_spec] at H

noncomputable def scalarData {u : I→K} (F₀ : ContactPoly K)
    (f : Model u (fun _=>0) 1) (lift : f.F=cLiftZ F₀)
    (lower : 5242874≤f.WF) (upper : f.WF≤5872020)
    (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0)
    (P : K[X]) (pd : P.natDegree≤wY) (pa : A≤(fits u P).card) (root : evalContact F₀ P=0) :
    {D : KerD45Data // D.W_F=f.WF ∧ D.F=F₀ ∧ D.y=u ∧ D.k=f.k ∧ D.P=P} := by
  let fc (e : KerDIdx wY f.WF 1) := (f.fc e).eval 0
  have eq₀ : evalZContact f.F 0=F₀ := by rw [lift,evalZContact_cLiftZ]
  have eq : F₀=∑ e,cC (fc e)*kerDBasisPoly e.val := by
    rw [←eq₀,f.eq,evalZContact_sum_kerD]
  have quart : (F₀.coeff 1).natDegree=4 := by
    rw [←mapCPoly_coeff_degree _ C_injective F₀ 1]
    change ((cLiftZ F₀).coeff 1).natDegree=4
    rw [←lift,f.quartic]
  let D : KerD45Data := {
    W_F:=f.WF
    hWF_lo:=by have w : wY=1048575 := rfl; omega
    hWF_hi:=by have w : wY=1048575 := rfl; omega
    f_coord:=fc
    y:=u
    k:=f.k
    hvan:=fun i => by
      have t := twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i)
        (linePow u (fun _=>0) 1 i) f.fc 0 (f.ord i)
      simpa only [B6407HybridP64.eval_linePow,mul_zero,add_zero] using t
    P:=P
    hPdeg:=pd
    Az:=fits u P
    hAz_card:=pa
    hagree:=fun i hi => (Finset.mem_filter.mp hi).2
    hFvan:=by rw [←eq]; exact root
    hf1_deg:=by rw [←eq]; exact quart
    hRes_ne:=by rw [←eq]; exact res }
  refine ⟨D,rfl,?_,rfl,rfl,rfl⟩
  unfold KerD45Data.F
  exact eq.symm

theorem scalarData_fit_set {u : I→K} (F₀ : ContactPoly K)
    (f : Model u (fun _=>0) 1) (lift : f.F=cLiftZ F₀)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020)
    (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0)
    (P : K[X]) (pd : P.natDegree≤wY) (pa : A≤(fits u P).card) (root : evalContact F₀ P=0) :
    (scalarData F₀ f lift lo hi res P pd pa root).val.Az=fits u P := rfl

theorem weight_cover {M : Type*} [Field M] (w WF : ℕ) (F : ContactPoly M)
    (wt : wdeg w F=WF) (nz : 0<WF) (cap : w-1≤WF) (slope : F.natDegree≤1) :
    WeightedCap w WF (F.coeff 0) ∧ WeightedCap w (WF-(w-1)) (F.coeff 1) ∧
      ((∃ j,(F.coeff 0).coeff j≠0 ∧ ((F.coeff 0).coeff j).natDegree+j*w=WF) ∨
       (∃ j,(F.coeff 1).coeff j≠0 ∧ ((F.coeff 1).coeff j).natDegree+j*w=WF-(w-1))) := by
  have f0 : WeightedCap w WF (F.coeff 0) := by
    intro j ne
    have h := (wdeg_le_iff _ _ _).mp wt.le 0 j _ (leadingCoeff_ne_zero.mpr ne)
    simpa using h
  have f1 : WeightedCap w (WF-(w-1)) (F.coeff 1) := by
    intro j ne
    have h := (wdeg_le_iff _ _ _).mp wt.le 1 j _ (leadingCoeff_ne_zero.mpr ne)
    simp only [one_mul] at h
    omega
  refine ⟨f0,f1,?_⟩
  by_contra no
  have f0' : ∀ j,(F.coeff 0).coeff j≠0 → ((F.coeff 0).coeff j).natDegree+j*w<WF := by
    intro j ne
    exact lt_of_le_of_ne (f0 j ne) (fun e => no (Or.inl ⟨j,ne,e⟩))
  have f1' : ∀ j,(F.coeff 1).coeff j≠0 → ((F.coeff 1).coeff j).natDegree+j*w<WF-(w-1) := by
    intro j ne
    exact lt_of_le_of_ne (f1 j ne) (fun e => no (Or.inr ⟨j,ne,e⟩))
  have b : wdeg w F≤WF-1 := (wdeg_le_iff _ _ _).mpr (fun k j i ne => by
    obtain c | c | c := (show k=0 ∨ k=1 ∨ 1<k by omega)
    · subst k
      have n : (F.coeff 0).coeff j≠0 := fun z => ne (by simp [z])
      have le := le_natDegree_of_ne_zero ne
      have h := f0' j n
      simp only [zero_mul,add_zero]
      omega
    · subst k
      have n : (F.coeff 1).coeff j≠0 := fun z => ne (by simp [z])
      have le := le_natDegree_of_ne_zero ne
      have h := f1' j n
      simp only [one_mul]
      omega
    · have z := coeff_eq_zero_of_natDegree_lt (slope.trans_lt c)
      simp [z] at ne)
  omega

private theorem map_ord {M N : Type*} [Field M] [Field N] [CharP M 2] [CharP N 2]
    (ι : M→+*N) (p : BiPoly M) (m : ℕ)
    (h : OrdinaryOrder p m) : OrdinaryOrder (p.map (mapRingHom ι)) m := by
  intro i j ij
  simp only [coeff_map,coe_mapRingHom]
  rw [h i j ij,map_zero]

private theorem extend_site {M N : Type*} [Field M] [Field N] [CharP M 2] [CharP N 2]
    (ι : M→+*N) (f h : BiPoly M) (x y a : M) (nz : a≠0)
    (ho : OrdinaryOrder (shiftBi x y h) 3)
    (ko : OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
    (fibre : residue (shiftBi x y h)=monomial 4 a) :
    let h' := shiftBi (ι x) (ι y) (h.map (mapRingHom ι))
    let f' := shiftBi (ι x) (ι y) (f.map (mapRingHom ι))
    OrdinaryOrder h' 3 ∧ OrdinaryOrder (corrected f' h') 5 ∧
      ∃ a' : N,a'≠0 ∧ residue h'=monomial 4 a' := by
  intro h' f'
  have e := map_ord ι _ _ ho
  rw [map_shiftBi] at e
  have e' := map_ord ι _ _ ko
  have kc (g j : BiPoly M) : (corrected g j).map (mapRingHom ι)=
      corrected (g.map (mapRingHom ι)) (j.map (mapRingHom ι)) := by
    simp [corrected,map_add,map_mul,Polynomial.map_C,Polynomial.map_X]
  rw [kc,map_shiftBi,map_shiftBi] at e'
  refine ⟨e,e',ι a,fun z => nz (ι.injective (z.trans (map_zero ι).symm)),?_⟩
  unfold h' residue
  rw [←map_shiftBi,Polynomial.map_map]
  have co : (evalRingHom (0:N)).comp (mapRingHom ι)=ι.comp (evalRingHom (0:M)) := by
    apply RingHom.ext
    intro p
    change (p.map ι).eval 0=ι (p.eval 0)
    rw [eval_map,←map_zero ι,eval₂_at_apply]
  rw [co,←Polynomial.map_map]
  change (residue (shiftBi x y h)).map ι=_
  rw [fibre,Polynomial.map_monomial]

/-- The native uniform all-regular scalar list across the low-fit shell
and the full checked weight band. -/
theorem uniform_low_shell_list {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (lower : 5504993≤f.WF) (upper : f.WF≤5511879)
    (two : ∀ i,f.k i=2)
    (regular : ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0)
    (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0)
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (shell : ∀ P∈S,A≤(fits u P).card ∧ (fits u P).card≤1482749)
    (roots : ∀ P∈S,evalContact F₀ P=0) : S.card≤19124761562659934 := by
  classical
  by_cases emp : S.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp emp]
  obtain ⟨P,hP⟩ := emp
  let D (Q : K[X]) (q : Q∈S) := scalarData F₀ f lift (by omega) (by omega) res Q (pd Q q) (shell Q q).1 (roots Q q)
  let D' := (D P hP).val
  have DF : D'.F=F₀ := (D P hP).property.2.1
  have Df0 : D'.f0=F₀.coeff 0 := by
    rw [KerD45Data.f0,DF]
  have Df1 : D'.f1=F₀.coeff 1 := by
    rw [KerD45Data.f1,DF]
  let ι : K→+*L := algebraMap K L
  let G := mapCPoly ι F₀
  let a := G.coeff 0
  let b := G.coeff 1
  have f0 : (F₀.coeff 0).natDegree≤5 := Df0 ▸ D'.f0_natDegree_le
  have f1 : (F₀.coeff 1).natDegree=4 := Df1 ▸ D'.f1_natDegree_eq
  have s0 : F₀.natDegree=1 := by
    rw [←mapCPoly_slope _ C_injective F₀]
    change (cLiftZ F₀).natDegree=1
    rw [←lift,f.slope]
  have gt : G.natDegree=1 := (mapCPoly_slope _ ι.injective _).trans s0
  have g0 : a.natDegree≤5 := (mapCPoly_coeff_degree _ ι.injective _ _).le.trans f0
  have g1 : b.natDegree=4 := (mapCPoly_coeff_degree _ ι.injective _ _).trans f1
  have gpa : G=C a+C b*X := by
    ext i
    rcases i with _|(_|i)
    · simp [a,b,coeff_mul_X]
    · simp [a,b,coeff_mul_X]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < i+2)]
      simp [coeff_mul_X]
  have ir : Irreducible (C a+C b*X : ContactPoly L) := by
    rw [←gpa]
    apply B6407ExteriorNative.closure_irreducible F₀ _ s0 f0 f1.le res
    apply native_irred
    change Irreducible (cLiftZ F₀)
    rw [←lift]
    exact f.irreducible
  have weight0 : wdeg wY F₀=f.WF := by
    rw [←mapCPoly_weight _ C_injective _ F₀]
    change wdeg wY (cLiftZ F₀)=f.WF
    rw [←lift,f.fw]
  have weight : wdeg 1048575 G=f.WF := (mapCPoly_weight _ ι.injective _ _).trans weight0
  obtain ⟨fw,hw,hit⟩ := weight_cover 1048575 f.WF G weight (by omega) (by omega) gt.le
  have mapf (j : ℕ) : G.coeff j=(F₀.coeff j).map (mapRingHom ι) := by
    simp only [G,mapCPoly,coeff_map,coe_mapRingHom]
  have mapr : resultant a b 5 4=(resultant (F₀.coeff 0) (F₀.coeff 1) 5 4).map ι := by
    change resultant (G.coeff 0) (G.coeff 1) 5 4=_
    rw [mapf,mapf]
    exact resultant_map_map (F₀.coeff 0) (F₀.coeff 1) 5 4 (mapRingHom ι)
  have rn : resultant a b 5 4≠0 := by
    rw [mapr]
    exact fun z => res (Polynomial.map_injective ι ι.injective (z.trans (Polynomial.map_zero _).symm))
  have rd : (resultant a b 5 4).natDegree≤9*f.WF-25*1048575+5 := by
    have h := D'.natDegree_ResY_le
    unfold KerD45Data.ResY at h
    rw [Df0,Df1,(D P hP).property.1] at h
    rw [mapr,natDegree_map_eq_of_injective ι.injective]
    exact h
  have wcap : f.WF-(1048575-1)=f.WF-1048575+1 := by omega
  rw [wcap] at hw hit
  refine uniform_list_from_geometry ι u S f.WF lower upper pd shell a b g0 g1 ir fw hw hit rn rd ?_ ?_
  · intro Q hh
    have g := map_evalContact ι F₀ Q
    rw [roots Q hh,Polynomial.map_zero,B6407ScalarSecant.eval_linear G gt.le] at g
    have eq : a.eval (Q.map ι)+b.eval (Q.map ι)*(Q.map ι).derivative=0 := g
    refine ⟨(eq_neg_iff_add_eq_zero.mpr eq).trans (CharTwo.neg_eq _),?_⟩
    have n := (D Q hh).val.f1_eval_P_ne_zero
    have df : (D Q hh).val.f1=F₀.coeff 1 := by
      rw [KerD45Data.f1,(D Q hh).property.2.1]
    rw [df,(D Q hh).property.2.2.2.2] at n
    change (G.coeff 1).eval (Q.map ι)≠0
    rw [mapf]
    have o := Polynomial.eval_map_apply (f := mapRingHom ι) (p := F₀.coeff 1) Q
    rw [show Q.map ι=(mapRingHom ι) Q from rfl,o]
    change ((F₀.coeff 1).eval Q).map ι≠0
    exact fun z => n (Polynomial.map_injective ι ι.injective (z.trans (Polynomial.map_zero _).symm))
  · intro i
    have t : D'.k i=2 := by rw [(D P hP).property.2.2.2.1]; exact two i
    have v : D'.y i=u i := congrFun (D P hP).property.2.2.1 i
    have ho : OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D'.y i) D'.f1) 3 := by
      intro i₁ i₂ lt
      exact (D'.local_biMult_f0_f1 i).2 _ _ (by rw [t]; exact lt)
    have ko := corrected_order_of_native D' i t
    have fibre := native_slope_fibre D' i t
    have coeff4 : D'.gj 2=(F₀.coeff 1).coeff 4 := by
      rw [←Df1]
      exact (D'.f1_coeff_even 2).symm
    have nz : (D'.gj 2).eval (BinaryIRSProfile.domain i)≠0 := by
      rw [coeff4]
      exact regular i
    rw [v,Df1] at ho fibre
    rw [v,Df0,Df1] at ko
    let x := BinaryIRSProfile.domain i
    let y := u i
    have e := extend_site ι (F₀.coeff 0) (F₀.coeff 1) x y _ nz ho ko fibre
    change OrdinaryOrder (shiftBi (ι x) (ι y) (G.coeff 1)) 3 ∧
      OrdinaryOrder (corrected (shiftBi (ι x) (ι y) (G.coeff 0))
        (shiftBi (ι x) (ι y) (G.coeff 1))) 5 ∧
      ∃ c : L,c≠0 ∧ residue (shiftBi (ι x) (ι y) (G.coeff 1))=monomial 4 c
    rw [mapf 0,mapf 1]
    exact e

/-- With the native minimum weight and the upper uniform ticket, the
same bound prices every uniform, all-regular weight in the scalar shell. -/
theorem uniform_low_shell_all_weights {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (lo : 5242874≤f.WF) (two : ∀ i,f.k i=2)
    (regular : ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0)
    (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0)
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (shell : ∀ P∈S,A≤(fits u P).card ∧ (fits u P).card≤1482749)
    (roots : ∀ P∈S,evalContact F₀ P=0) : S.card≤19124761562659934 := by
  by_cases upper : 5511879≤f.WF
  · exact (B6407UniformUpperScalar.upper_list F₀ f lift ⟨upper,two⟩ S pd
      (fun P hP => (shell P hP).1) roots).trans (by decide)
  · by_cases empty : S.Nonempty
    · obtain ⟨P,hP⟩ := empty
      have hi : f.WF≤5511879 := by omega
      let D := scalarData F₀ f lift lo (by omega) res P (pd P hP) (shell P hP).1 (roots P hP)
      have dk : ∀ i,D.val.k i=2 := by
        intro i
        rw [D.property.2.2.2.1]
        exact two i
      have weight := B6407UniformNative.weight D.val (B6407UniformNative.count_of_uniform D.val dk)
      rw [D.property.1] at weight
      exact uniform_low_shell_list F₀ f lift weight hi two regular res S pd shell roots
    · simp [Finset.not_nonempty_iff_eq_empty.mp empty]

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
