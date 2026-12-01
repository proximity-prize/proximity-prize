import ProximityPrize.SubmissionBinaryLower.PrefixNativeConditions6407
import ProximityPrize.SubmissionBinaryLower.PrefixProfileNativeBlocks6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Prefix B6401ContactKerD B6401QuotInterp B6407Table4Common B6402HardFactor
open B6401Params (wY)
open B6401FactorBound (cLiftZ)
open B6407HybridP64 (A)
open B6407ExteriorIncidence (LowFactorCap)
open B6407HardScalarResidual (fits)
open B6407MixedRegular
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem linear_form {F : Type*} [Field F] (Q : ContactPoly F) (cap : Q.natDegree≤1) :
    Q=C (Q.coeff 0)+C (Q.coeff 1)*X := by
  ext j
  rcases j with _|(_|j)
  · simp [coeff_mul_X]
  · simp [coeff_mul_X]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j+2)]
    simp [coeff_mul_X]

/-- The full nonuniform scalar supply. All coordinates and centers are
constructed from the actual native inputs and finite Taylor forests. -/
theorem native_center_supply : NativeCenterSupply := by
  intro u F₀ f lift _ res S pd shell roots D wd fd kd yd feasible
  let wf := D.W_F
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,low,high⟩ := feasible
  have lo : 5242874≤wf := low
  have hi : wf≤5872020 := by
    change (wf:ℚ)/1048575≤28/5 at high
    have e := (div_le_iff₀ (by norm_num : (0:ℚ)<1048575)).mp high
    exact_mod_cast (show (wf:ℚ)≤5872020 by linarith)
  have lo' : 5242874≤f.WF := wd ▸ lo
  have hi' : f.WF≤5872020 := wd ▸ hi
  have Df0 : D.f0=F₀.coeff 0 := by rw [KerD45Data.f0,fd]
  have Df1 : D.f1=F₀.coeff 1 := by rw [KerD45Data.f1,fd]
  have f0 : (F₀.coeff 0).natDegree≤5 := Df0 ▸ D.f0_natDegree_le
  have f1 : (F₀.coeff 1).natDegree=4 := Df1 ▸ D.f1_natDegree_eq
  have s0 : F₀.natDegree=1 := by
    rw [←mapCPoly_slope _ C_injective F₀]
    change (cLiftZ F₀).natDegree=1
    rw [←lift,f.slope]
  have Dshape : D.F=(C D.f0+C D.f1*X : ContactPoly K) := by
    rw [Df0,Df1,fd]
    exact linear_form _ s0.le
  have ir0 : Irreducible F₀ := by
    apply native_irred
    change Irreducible (cLiftZ F₀)
    rw [←lift]
    exact f.irreducible
  have dir : Irreducible (C D.f0+C D.f1*X : ContactPoly K) := by rw [←Dshape,fd]; exact ir0
  let ι : K→+*L := algebraMap K L
  let G := mapCPoly ι F₀
  let a := G.coeff 0
  let b := G.coeff 1
  have gt : G.natDegree=1 := (mapCPoly_slope _ ι.injective _).trans s0
  have g0 : a.natDegree≤5 := (mapCPoly_coeff_degree _ ι.injective _ _).le.trans f0
  have g1 : b.natDegree=4 := (mapCPoly_coeff_degree _ ι.injective _ _).trans f1
  have ir : Irreducible (C a+C b*X : ContactPoly L) := by
    rw [←linear_form G gt.le]
    exact B6407ExteriorNative.closure_irreducible F₀ ir0 s0 f0 f1.le res
  have weight0 : wdeg wY F₀=wf := by
    rw [←mapCPoly_weight _ C_injective _ F₀]
    change wdeg wY (cLiftZ F₀)=wf
    rw [←lift,f.fw]
    exact wd.symm
  have weight : wdeg 1048575 G=wf := (mapCPoly_weight _ ι.injective _ _).trans weight0
  obtain ⟨fw,hw,hit⟩ := weight_cover 1048575 wf G weight (by omega) (by omega) gt.le
  have wcap : wf-(1048575-1)=wf-1048575+1 := by omega
  rw [wcap] at hw hit
  have mapf (j : ℕ) : G.coeff j=(F₀.coeff j).map (mapRingHom ι) := by
    simp only [G,mapCPoly,coeff_map,coe_mapRingHom]
  have mapr : resultant a b 5 4=(resultant (F₀.coeff 0) (F₀.coeff 1) 5 4).map ι := by
    change resultant (G.coeff 0) (G.coeff 1) 5 4=_
    rw [mapf,mapf]
    exact resultant_map_map (F₀.coeff 0) (F₀.coeff 1) 5 4 (mapRingHom ι)
  have rn : resultant a b 5 4≠0 := by
    rw [mapr]
    exact fun z => res (Polynomial.map_injective ι ι.injective (z.trans (Polynomial.map_zero _).symm))
  have rd : (resultant a b 5 4).natDegree≤9*wf-25*1048575+5 := by
    have e := D.natDegree_ResY_le
    unfold KerD45Data.ResY at e
    rw [Df0,Df1] at e
    rw [mapr,natDegree_map_eq_of_injective ι.injective]
    exact e
  have graph (P : K[X]) (hp : P∈S) :
      a.eval (P.map ι)=b.eval (P.map ι)*(P.map ι).derivative ∧ b.eval (P.map ι)≠0 := by
    have g := map_evalContact ι F₀ P
    rw [roots P hp,Polynomial.map_zero,B6407ScalarSecant.eval_linear G gt.le] at g
    have eq : a.eval (P.map ι)+b.eval (P.map ι)*(P.map ι).derivative=0 := g
    refine ⟨(eq_neg_iff_add_eq_zero.mpr eq).trans (CharTwo.neg_eq _),?_⟩
    let data := scalarData F₀ f lift lo' hi' res P (pd P hp) (shell P hp).1 (roots P hp)
    have n := data.val.f1_eval_P_ne_zero
    have df : data.val.f1=F₀.coeff 1 := by rw [KerD45Data.f1,data.property.2.1]
    rw [df,data.property.2.2.2.2] at n
    change (G.coeff 1).eval (P.map ι)≠0
    rw [mapf]
    have o := Polynomial.eval_map_apply (f := mapRingHom ι) (p := F₀.coeff 1) P
    rw [show P.map ι=(mapRingHom ι) P from rfl,o]
    change ((F₀.coeff 1).eval P).map ι≠0
    exact fun z => n (Polynomial.map_injective ι ι.injective (z.trans (Polynomial.map_zero _).symm))
  have cap (i : I) : D.k i≤3 := by
    rw [kd]
    exact BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  apply center_from_receiver_blocks ι u S D cap lo hi pd (fun P hp => (shell P hp).2)
    a b g0 g1 ir fw hw hit rn rd graph
  intro i
  let j : Fin 4 := ⟨D.k i,by have e := cap i; omega⟩
  let x := ι (BinaryIRSProfile.domain i)
  let y := ι (u i)
  let H := wf-1048575+1
  have exactOrder := exact_contact_of_model F₀ f lift D wd fd kd yd i
  have cond := native_receiver_conditions ι D i (cap i) Dshape dir exactOrder
  rw [Df0,Df1,yd,←mapf,←mapf] at cond
  apply receiver_block S ι H (by dsimp [H]; omega) x y j a b g0 g1 ir rn cond
  · exact fun P hp => ⟨(graph P hp).2,(graph P hp).1⟩
  · intro P hp
    have h := natDegree_le_of_dvd (pow_rootMultiplicity_dvd (b.eval (P.map ι)) x) (graph P hp).2
    have pdeg : (P.map ι).natDegree≤1048575 := natDegree_map_le.trans (pd P hp)
    have e := eval_degree_le_of_cap _ _ b (P.map ι) pdeg hw
    exact (by simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using h :
      rootMultiplicity x (b.eval (P.map ι))≤(b.eval (P.map ι)).natDegree).trans e
  · intro isThird P hp
    have hthree : D.k i=3 := congrArg Fin.val isThird
    rw [kd] at hthree
    have fits := B6407ScalarFibre.order_three_fits f lift i hthree P (roots P hp)
    change (P.map ι).eval (ι (BinaryIRSProfile.domain i))=ι (u i)
    rw [eval_map,eval₂_at_apply,fits]
  · intro P hp
    unfold fitAt fits
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have eq : (P.map ι).eval x=y ↔ P.eval (BinaryIRSProfile.domain i)=u i := by
      unfold x y
      rw [eval_map,eval₂_at_apply,ι.injective.eq_iff]
    simp [eq]



theorem protocol (labels : B6407TotalDegreeLabel.RemainingLabels) :
    ProtocolClaim 6408 78705151 268435456 :=
  protocol_of_center labels native_center_supply

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile
