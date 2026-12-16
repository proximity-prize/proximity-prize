import ProximityPrize.SubmissionBinaryLower.PrefixResultantScale6407
import ProximityPrize.SubmissionBinaryLower.ExteriorNativeWeights6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401QuotInterp B6401KerDOrders B6401ResLineOrd P64LineOrder
open B6407MixedRegular (mapCPoly)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common
open B6401FactorBound (cLiftZ cLiftZ_sum_kerDBasisPoly)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem lifted_local_shift {w W s : ℕ} (x y : K) (fc : KerDIdx w W s→K) :
    mapCPoly Polynomial.C (∑ e,locC (fc e)*kerDLocalPoly x y e.val)=
      ∑ e,locC (C (fc e))*kerDLocalPoly (C x) (C y) e.val := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [mapCPoly,kerDLocalPoly,locC,locT,locW,locR,localU,
    Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]

private theorem lifted_order {w W s m : ℕ} (x y : K) (fc : KerDIdx w W s→K)
    (h : twOrdGE (∑ e,locC (fc e)*kerDLocalPoly x y e.val) m) :
    twOrdGE (∑ e,locC (C (fc e))*kerDLocalPoly (C x) (C y) e.val) m := by
  rw [←lifted_local_shift]
  intro i j ij
  unfold twCoeff at *
  simp only [mapCPoly,coe_mapRingHom,coeff_map]
  have e := h i j ij
  unfold twCoeff at e
  rw [e,Polynomial.map_zero]

theorem map_shiftBi {R S : Type*} [CommRing R] [CommRing S]
    (ι : R→+*S) (x y : R) (p : BiPoly R) :
    (shiftBi x y p).map (mapRingHom ι)=shiftBi (ι x) (ι y) (p.map (mapRingHom ι)) := by
  unfold shiftBi
  rw [Polynomial.map_comp,Polynomial.map_map,Polynomial.map_map,Polynomial.map_add,
    Polynomial.map_C,Polynomial.map_X,coe_mapRingHom,Polynomial.map_C]
  have coh : (mapRingHom ι).comp (compRingHom (C x+X))=
      (compRingHom (C (ι x)+X)).comp (mapRingHom ι) := by
    apply RingHom.ext
    intro q
    change (q.comp (C x+X)).map ι=(q.map ι).comp (C (ι x)+X)
    rw [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X]
  rw [coh]

private theorem lineShift_lifted (p : BiPoly K) (x y : K) :
    lineShift (p.map (mapRingHom Polynomial.C)) x (C y)=
      (shiftBi x y p).map (mapRingHom Polynomial.C) := by
  rw [map_shiftBi,←lineShiftHom_apply]
  unfold lineShiftHom shiftBi
  simp only [RingHom.comp_apply,coe_mapRingHom,coe_compRingHom]
  rw [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  simp only [coe_compRingHom,C_comp,add_comm]

theorem corrected_order_of_native_at (D : KerD45Data) (i : I) :
    OrdinaryOrder (corrected (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0)
      (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1)) (2*D.k i+1) := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  let fc (e : KerDIdx wY D.W_F 1) := C (D.f_coord e)
  have seeded := lifted_order x y D.f_coord (D.hvan i)
  have q := biOrdGE_v_sf1_add_s_sf0 (k:=D.k i) D.hwY_pos x (C y) fc seeded
  have factor : (∑ e,cC (fc e)*kerDBasisPoly e.val)=cLiftZ D.F := by
    unfold KerD45Data.F
    exact (cLiftZ_sum_kerDBasisPoly D.f_coord).symm
  rw [factor] at q
  dsimp only at q
  have f0 : ((cLiftZ D.F).coeff 0)=D.f0.map (mapRingHom Polynomial.C) := by
    unfold cLiftZ KerD45Data.f0
    simp only [coeff_map,coe_mapRingHom]
  have f1 : ((cLiftZ D.F).coeff 1)=D.f1.map (mapRingHom Polynomial.C) := by
    unfold cLiftZ KerD45Data.f1
    simp only [coeff_map,coe_mapRingHom]
  rw [f0,f1,lineShift_lifted,lineShift_lifted] at q
  let p := corrected (shiftBi x y D.f0) (shiftBi x y D.f1)
  have e : p.map (mapRingHom (Polynomial.C : K→+*K[X])) =
      X*((shiftBi x y D.f1).map (mapRingHom Polynomial.C))+
        C (X:(Polynomial K)[X])*((shiftBi x y D.f0).map (mapRingHom Polynomial.C)) := by
    simp [p,corrected,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,add_comm]
  intro a b ab
  have h := q a b (by simpa using ab)
  rw [←e,coeff_map,Polynomial.coe_mapRingHom,coeff_map] at h
  exact C_injective (h.trans C_0.symm)

theorem corrected_order_of_native (D : KerD45Data) (i : I) (two : D.k i=2) :
    OrdinaryOrder (corrected (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0)
      (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1)) 5 := by
  simpa only [two,show (2*2+1:ℕ)=5 by decide] using corrected_order_of_native_at D i

theorem shift_degree {R : Type*} [CommRing R] (p : BiPoly R) (x y : R) :
    (shiftBi x y p).natDegree=p.natDegree := by
  let f : R[X]→+*R[X] := compRingHom (C x+X)
  have injective : Function.Injective f := by
    have e : (⇑f : R[X]→R[X])=taylor x := by
      funext p
      simp [f,taylor_apply,add_comm]
    rw [e]
    exact (taylorEquiv x).injective
  change ((p.map f).comp (C (C y)+X)).natDegree=p.natDegree
  rw [add_comm]
  exact (natDegree_taylor (p.map f) (C y)).trans (natDegree_map_eq_of_injective injective _)

theorem shift_resultant_exact_left {R : Type*} [CommRing R] (f g : BiPoly R)
    (x y : R) (m n : ℕ) (fd : f.natDegree=m) (gd : g.natDegree≤n) :
    resultant (shiftBi x y f) (shiftBi x y g) m n=(resultant f g m n).comp (C x+X) := by
  let mapX : R[X]→+*R[X] := compRingHom (C x+X)
  have inj : Function.Injective mapX := by
    have e : (⇑mapX : R[X]→R[X])=taylor x := by
      funext p
      simp [mapX,taylor_apply,add_comm]
    rw [e]
    exact (taylorEquiv x).injective
  have e := B6407ShearOrdinate.slope_resultant_translation
    (f.map mapX) (g.map mapX) (C y) m n
    ((natDegree_map_eq_of_injective inj _).trans fd)
    ((natDegree_map_eq_of_injective inj _).le.trans gd)
  change resultant ((f.map mapX).comp (C (C y)+X)) ((g.map mapX).comp (C (C y)+X)) m n=_
  rw [show C (C y)+X=X+C (C y) by ring]
  change resultant (taylor (C y) (f.map mapX)) (taylor (C y) (g.map mapX)) m n=_
  rw [e,resultant_map_map]
  rfl

theorem native_slope_fibre (D : KerD45Data) (i : I) (two : D.k i=2) :
    (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).map (evalRingHom 0)=
      monomial 4 ((D.gj 2).eval (BinaryIRSProfile.domain i)) := by
  set x := BinaryIRSProfile.domain i
  set y := D.y i
  let h := shiftBi x y D.f1
  have ord (a b : ℕ) (lo : a+b<3) : (h.coeff b).coeff a=0 :=
    (D.local_biMult_f0_f1 i).2 a b (by rw [two]; exact lo)
  have rise : (h.coeff 4).eval 0=(D.gj 2).eval x := by
    dsimp only [h]
    rw [D.shiftBi_f1_eq,Fin.sum_univ_three]
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
    norm_num
    simp [KerD45Data.A1sh,KerD45Data.Bsh,KerD45Data.gj,eval_comp]
  have odd : h.coeff 3=0 := by
    dsimp only [h]
    rw [D.shiftBi_f1_eq,Fin.sum_univ_three]
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
    norm_num
  have cap : h.natDegree≤4 := (shift_degree _ _ _).le.trans D.f1_natDegree_eq.le
  apply Polynomial.ext
  intro j
  rw [coeff_map]
  change (h.coeff j).eval 0=(monomial 4 ((D.gj 2).eval x)).coeff j
  by_cases eq : j=4
  · subst j
    simpa only [coeff_monomial_same] using rise
  rw [coeff_monomial,Finsupp.single_apply,if_neg (Ne.symm eq)]
  by_cases small : j<3
  · rw [←coeff_zero_eq_eval_zero,ord 0 j (by omega)]
  by_cases e : j=3
  · rw [e,odd,eval_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]

theorem open_regular_at {L : Type*} [Field L] [CharP L 2]
    (f h : BiPoly L) (x y a : L) (fd : f.natDegree≤5) (hd : h.natDegree=4) (regular : a≠0)
    (ho : OrdinaryOrder (shiftBi x y h) 3)
    (ko : OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
    (fibre : (shiftBi x y h).map (evalRingHom 0)=monomial 4 a) :
    let sf := shiftBi x y f
    let sh := shiftBi x y h
    ∃ V W : BiPoly L,
      OrdinaryOrder sh 3 ∧ OrdinaryOrder (corrected sf sh) 5 ∧ ¬OrdinaryOrder (corrected sf sh) 6 ∧
      blow sh=C (X:L[X])^3*V ∧ blow (corrected sf sh)=C (X:L[X])^5*W ∧
      (X:L[X])^11*resultant V W 4 5=(resultant f h 5 4).comp (C x+X) := by
  intro sf sh
  have exactK := corrected_exact_five sf sh a regular fibre ko
  obtain ⟨V,hv⟩ := blow_divisible sh 3 ho
  obtain ⟨W,hw⟩ := blow_divisible (corrected sf sh) 5 ko
  have degree : sh.natDegree=4 := (shift_degree _ _ _).trans hd
  refine ⟨V,W,ho,exactK.1,exactK.2,hv,hw,?_⟩
  have swap : resultant h f 4 5 = resultant f h 5 4 := by
    simpa only [show (-1 : L[X]) ^ (4 * 5 : ℕ) = 1 by norm_num, one_mul] using
      (resultant_comm h f 4 5)
  exact (regular_opening_resultant sf sh V W degree.le hv hw).trans
    ((shift_resultant_exact_left h f x y 4 5 hd fd).trans
      (congrArg (fun q : L[X] => q.comp (C x+X)) swap))


end ProximityPrize.SubmissionBinaryLower.B6407Prefix
