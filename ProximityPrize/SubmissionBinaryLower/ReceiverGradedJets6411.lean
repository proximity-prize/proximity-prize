import ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
import ProximityPrize.SubmissionBinaryLower.GradedShearOrdinateSupport6407
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
open B6402SeedCoordinates B6401ResLineOrd B6407HomogeneousShear B6407GradedShear B6402QuotientSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
local notation (priority := high) "X" => Polynomial.X

theorem jet_sum {K ι : Type*} [CommRing K] (s:Finset ι) (p:ι→K[X][X]) (n:ℕ)
    (h:∀ a∈s,JetCap (p a) n) : JetCap (∑ a∈s,p a) n := by
  intro i j b
  rw [finsetSum_coeff,finsetSum_coeff]
  exact Finset.sum_eq_zero (fun a ha => h a ha i j b)

private theorem padded_mul {R : Type*} [CommRing R] (F G H:R[X]) (n m:ℕ)
    (hn:G.natDegree ≤ n) (hm:H.natDegree ≤ m) (hf:F.natDegree ≤ 1) :
    resultant F (G*H) 1 (n+m)=resultant F G 1 n*resultant F H 1 m := by
  let g:=G.natDegree
  let h:=H.natDegree
  have nr : n=g+(n-g) := by dsimp only [g];omega
  have mr : m=h+(m-h) := by dsimp only [h];omega
  have lhs : n+m=(g+h)+((n-g)+(m-h)) := by dsimp only [g,h];omega
  have mul := resultant_mul_right F G H 1 hf
  rw [lhs,resultant_add_right_deg _ _ _ _ _ (natDegree_mul_le),mul]
  rw [nr,resultant_add_right_deg _ _ _ _ _ (by rfl : G.natDegree ≤ g)]
  rw [mr,resultant_add_right_deg _ _ _ _ _ (by rfl : H.natDegree ≤ h)]
  simp only [←nr,←mr,pow_add]
  ring

private theorem padded_pow {R : Type*} [CommRing R] (F H:R[X]) (n:ℕ)
    (hH:H.natDegree ≤ 1) (hf:F.natDegree ≤ 1) :
    resultant F (H^n) 1 n=(resultant F H 1 1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,padded_mul F (H^n) H n 1 ((natDegree_pow_le_of_le n hH).trans (by simp)) hH hf,
      ih,pow_succ]

private theorem diagonal_coeff {R:Type*} [CommRing R] (G:R[X][X]) (d k:ℕ) (h:Homogeneous d G) :
    G.coeff k=C ((G.coeff k).coeff (d-k))*X^(d-k) := by
  rw [C_mul_X_pow_eq_monomial]
  apply Polynomial.ext
  intro j
  by_cases e:j=d-k
  · subst j; simp
  · rw [coeff_monomial,Finsupp.single_apply,if_neg (Ne.symm e),h _ _ (by omega)]

private theorem diagonal_vanish {R:Type*} [CommRing R] (G:R[X][X]) (d k:ℕ)
    (h:Homogeneous d G) (dk:d<k) : G.coeff k=0 := by
  apply Polynomial.ext
  intro j
  rw [h _ _ (by omega),coeff_zero]

private theorem mapped_homogeneous {R B:Type*} [CommRing R] [CommRing B] (φ:R→+*B)
    (G:R[X][X]) (d:ℕ) (h:Homogeneous d G) : Homogeneous d (G.map (Polynomial.mapRingHom φ)) := by
  intro k j e
  simp only [coeff_map,Polynomial.coe_mapRingHom,h k j e,map_zero]

private theorem res_mapped_shear {K:Type*} [CommRing K] [CharP K 2] (F:K[X][X][X])
    (a b:K[X]) : resultant F (nativeLinear a b) 1 1=C a*F.coeff 0+C b*X*F.coeff 1 := by
  rw [resultant_deg1_char2]
  simp [Finset.sum_range_succ,nativeLinear,coeff_mul_X,add_comm]

/-- Evaluate any one grade of the actual shear basis in the chart around a fixed spatial centre. -/
theorem resolved_graded_jets6411 {K:Type*} [CommRing K] [CharP K 2]
    (F G : K[X][X][X]) (a b:K[X]) (J s d e:ℕ)
    (linear:F.natDegree ≤ 1) (gdeg:G.natDegree ≤ s-e) (graded:Homogeneous (d-e) G)
    (ee:e=d-J) (es:e ≤ s) (ds:d ≤ J+s)
    (free:JetCap (F.coeff 0) 4) (slope:JetCap (F.coeff 1) 0)
    (shear:JetCap (C a*F.coeff 0+C b*X*F.coeff 1) 2) :
    JetCap (resultant F (nativeLinear a b^e*G) 1 s) (J+3*s) := by
  classical
  let lin:=nativeLinear a b
  have ldeg : lin.natDegree ≤ 1 := by
    dsimp only [lin,nativeLinear]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · rw [natDegree_C]; decide
  have lp : (lin^e).natDegree ≤ e := (natDegree_pow_le_of_le e ldeg).trans (by simp)
  change JetCap (resultant F (lin^e*G) 1 s) _
  have h := padded_mul F (lin^e) G e (s-e) lp gdeg linear
  rw [Nat.add_sub_of_le es] at h
  rw [h,padded_pow F lin e ldeg linear,show resultant F lin 1 1=_ from res_mapped_shear F a b,
    resultant_deg1_char2,Finset.mul_sum]
  apply jet_sum
  intro k hk
  have ks : k ≤ s-e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases dk:k ≤ d-e
  · rw [diagonal_coeff G _ _ graded]
    have ej := jet_scored_block (F.coeff 0) (F.coeff 1) (C a*F.coeff 0+C b*X*F.coeff 1)
      ((G.coeff k).coeff (d-e-k)) J s d e k free slope shear ee ds (by omega) (by omega)
    convert ej using 1 <;> ring
  · rw [diagonal_vanish G _ _ graded (by omega),zero_mul,zero_mul,mul_zero]
    intro i j _;simp


private theorem mapped_line {R B:Type*} [CommRing R] [CommRing B] (φ:R→+*B) (a b:R) :
    (nativeLinear a b).map (Polynomial.mapRingHom φ)=nativeLinear (φ a) (φ b) := by
  simp only [nativeLinear,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    Polynomial.coe_mapRingHom]

/-- The same bound for the entire graded source after an arbitrary spatial coordinate
homomorphism (in particular after Taylor expansion at a constant algebraic root). -/
theorem native_graded_jet_cap6411 {K F:Type*} [CommRing K] [CharP K 2] [Field F] [CharP F 2]
    (φ:F[X][X]→+*K[X]) (f:K[X][X][X]) (a:F[X][X]) (w W s q T J:ℕ) (hw:0<w)
    (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→F)
    (linear:f.natDegree ≤ 1) (free:JetCap (f.coeff 0) 4) (slope:JetCap (f.coeff 1) 0)
    (shear:JetCap (C (φ a)*f.coeff 0+C (φ a.derivative)*X*f.coeff 1) 2) :
    JetCap (resultant f ((gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ)) 1 s) (J+3*s) := by
  classical
  let Ds:=Grades w W s q T J a.natDegree (seedDegree a)
  let r : Ds→ℕ:=fun d=>cut J d.val.val
  let B (d:Ds):=(gradedSlice a w W s q T J u d).map (Polynomial.mapRingHom φ)
  let H (d:Ds):=nativeLinear (φ a) (φ a.derivative)^(r d)*B d
  have term (d:Ds):JetCap (resultant f (H d) 1 s) (J+3*s) := by
    obtain ⟨_,sl,_,_⟩:= source_bounds hw
      (extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
        (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val) (fun i => u ⟨d,i⟩))
    have gr := diagonal_source hw (fun i => u ⟨d,i⟩)
    change Homogeneous (d.val.val-r d) (gradedSlice a w W s q T J u d) at gr
    change (gradedSlice a w W s q T J u d).natDegree ≤ s-r d at sl
    have rr := d.property.2.1
    change r d ≤ s at rr
    exact resolved_graded_jets6411 f (B d) (φ a) (φ a.derivative) J s d.val.val (r d) linear
      (natDegree_map_le.trans sl) (mapped_homogeneous φ _ _ gr) rfl rr
      (by dsimp only [r,cut] at rr;omega) free slope shear
  have gs : (gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ)=∑ d:Ds,H d := by
    change (∑ d:Ds,nativeLinear a a.derivative^(r d)*gradedSlice a w W s q T J u d).map _=_
    simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,mapped_line,H,B]
  rw [gs]
  have addRes : resultant f (∑ d:Ds,H d) 1 s=∑ d:Ds,resultant f (H d) 1 s := by
    simp only [resultant_deg1_char2,finsetSum_coeff,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [addRes]
  exact jet_sum _ _ _ (fun d _ => term d)

#print axioms native_graded_jet_cap6411
#print axioms resolved_graded_jets6411
end ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
