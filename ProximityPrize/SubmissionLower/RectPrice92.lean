import ProximityPrize.SubmissionLower.RectJet92

/- Extend Jet88 of gunjoh001 (8991a39f, Apache-2.0) to the two native
   seed widths. Codex GPT-6. -/
noncomputable section
namespace Research6969.RectJet92
open Jet88 (Coord Base Word wz joint ewz ejoin dy dz zz node88 Bag mem_bag test test_bound
  test_eval plane plane_flat plane_eval cylinder cylinder_prime cylinder_ndvd price supplies_from_nodes)
open MvPolynomial
open scoped Classical Differential
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

section
open Finset
variable {F:Type*} [Field F] (a:ℕ) (b:Side)
private def quad2 (w y x z:ℕ) : Coord →₀ ℕ :=
  ((Finsupp.equivFunOnFinite.symm ![x,z]).optionElim y).optionElim w

private theorem degree_pair (m:Fin 2 →₀ ℕ) : m.degree=m 0+m 1 := by
  change m.sum (fun _ n=>n)=m 0+m 1
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two]

@[simp] private theorem quad2_w (w y x z:ℕ) : quad2 w y x z none=w := by simp [quad2]
@[simp] private theorem quad2_y (w y x z:ℕ) : quad2 w y x z (some none)=y := by simp [quad2]
@[simp] private theorem quad2_x (w y x z:ℕ) : quad2 w y x z (some (some 0))=x := by simp [quad2]
@[simp] private theorem quad2_z (w y x z:ℕ) : quad2 w y x z (some (some 1))=z := by simp [quad2]
private theorem quad2_eta (m:Coord →₀ ℕ) :
    quad2 (m none) (m (some none)) (m (some (some 0))) (m (some (some 1)))=m := by
  ext i
  rcases i with _|(_|i)
  · simp
  · simp
  · fin_cases i <;> simp

private theorem lift_monomial (k w y x z:ℕ) (hw:w≤k) (hy:w+y≤a*k) (hx:x≤b 0*k) (hz:z≤b 1*k) :
    ∃ Q:MvPolynomial (pts 1 a b) F, Q.totalDegree≤k ∧
      pack F a b Q=monomial (quad2 w y x z) 1 := by
  classical
  induction k generalizing w y x z with
  | zero =>
    simp only [Nat.mul_zero] at hy hx hz
    have : w=0 := by omega
    have : y=0 := by omega
    have : x=0 := by omega
    have : z=0 := by omega
    subst_vars
    have zero : quad2 0 0 0 0=0 := (quad2_eta (0:Coord→₀ℕ))
    exact ⟨1,by simp,by simp [pack,zero]⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hy hx hz
    let W:=min w 1
    let yy:=min y (a-W)
    let xx:=min x (b 0)
    let zz:=min z (b 1)
    have vw : W ≤ a := by
      by_cases h : a = 0
      · subst a; simp at hy; dsimp [W];omega
      · dsimp [W];omega
    have pw : w-W ≤ a*k := by
      by_cases h : a = 0
      · subst a; simp at hy; omega
      · have hk := Nat.le_mul_of_pos_left k (by omega : 0 < a)
        dsimp [W];omega
    have yp : (w-W)+(y-yy)≤a*k := by dsimp [yy,W] at *;omega
    have restx : x-xx ≤ b 0*k := by dsimp [xx];omega
    have restz : z-zz ≤ b 1*k := by dsimp [zz];omega
    obtain ⟨Q,bound,eq⟩:=ih (w-W) (y-yy) (x-xx) (z-zz) (by dsimp [W];omega) yp restx restz
    have fits : quad2 W yy xx zz ∈ pts 1 a b := by
      simp only [pts,Set.mem_ofPred_eq,Finsupp.some_apply,quad2_w,quad2_y]
      refine ⟨by dsimp [W];omega,by dsimp [yy];omega,?_⟩
      intro i
      fin_cases i <;> simp [xx,zz]
    let slot : pts 1 a b := ⟨_,fits⟩
    have add : quad2 W yy xx zz+quad2 (w-W) (y-yy) (x-xx) (z-zz)=quad2 w y x z := by
      ext i
      rcases i with _|(_|i)
      · simp only [Finsupp.add_apply,quad2_w];dsimp [W];omega
      · simp only [Finsupp.add_apply,quad2_y];dsimp [yy];omega
      · fin_cases i
        · simp only [Finsupp.add_apply,Fin.zero_eta,quad2_x];dsimp [xx];omega
        · simp only [Finsupp.add_apply,Fin.mk_one,quad2_z];dsimp [zz];omega
    refine ⟨MvPolynomial.X slot*Q,(totalDegree_mul _ _).trans ?_,?_⟩
    · rw [totalDegree_X];omega
    · rw [map_mul,eq,pack,aeval_X,monomial_mul_monomial,one_mul]
      exact congrArg (fun m=>monomial m (1:F)) add


theorem exists_lift (k:ℕ) (f:MvPolynomial (Coord) F)
    (support:f∈box F k (a*k) (scale b k)) :
    ∃ Q:MvPolynomial (pts 1 a b) F, Q.totalDegree≤k ∧
      pack F a b Q=f := by
  classical
  have per (m:f.support) :
      ∃ Q:MvPolynomial (pts 1 a b) F, Q.totalDegree≤k ∧
        pack F a b Q=monomial m.val 1 := by
    obtain ⟨hy,hz⟩:=(support m.property).2
    obtain ⟨Q,hq,eq⟩:=lift_monomial (F:=F) a b k _ _ _ _ (support m.property).1 hy (hz 0) (hz 1)
    exact ⟨Q,hq,eq.trans (congrArg (fun d=>monomial d (1:F)) (quad2_eta m.val))⟩
  choose Q bound eq using per
  refine ⟨∑ m:f.support,MvPolynomial.C (f.coeff m.val)*Q m,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro m _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add];exact bound m)
  · simp only [map_sum,map_mul,pack,aeval_C,algebraMap_eq] at eq ⊢
    simp_rw [eq,C_mul_monomial,mul_one]
    rw [Finset.sum_coe_sort f.support (fun m=>monomial m (f.coeff m))]
    exact f.support_sum_monomial_coeff

end
section
variable {F:Type*} [Field F] [Differential F] {A B:Word F}
theorem test_box {r:ℕ} {s:Side} (hr : 1 ≤ r)
    (ha : A ∈ box F 0 r s) (hb : B ∈ box F 0 (r+1) s)
    (t : ℕ) (c : F) (f : Fin (t+1) → F) :
    test A B t c f ∈ box F (t+1) (r*(t+1)) (scale s (t+1)) := by
  have ja {P:Word F} {a:ℕ} (h : P ∈ box F 0 a s) : P ∈ Bag F joint a := by
    exact mem_bag.mpr (mem_box.mp h).2.1
  have ga := mem_box.mp ha
  have gb := mem_box.mp hb
  apply mem_box.mpr
  refine ⟨?_,?_,?_⟩
  · have v := test_bound (mem_bag.mpr ga.1) (mem_bag.mpr gb.1) (le_refl 0)
      (d:=1) rfl t c f
    exact (mem_bag.mp v).trans (by change 1 + t*(0+1) ≤ _;omega)
  · have v := test_bound (ja ha) (ja hb) hr (d:=0) rfl t c f
    apply (mem_bag.mp v).trans
    change 1+t*(r+0) ≤ _
    rw [Nat.add_zero,Nat.mul_succ,Nat.mul_comm t r];omega
  · intro i
    have v := test_bound (mem_bag.mpr (ga.2.2 i)) (mem_bag.mpr (gb.2.2 i)) (Nat.zero_le _)
      (d:=0) rfl t c f
    apply (mem_bag.mp v).trans
    change 0+t*(s i+0) ≤ s i*(t+1)
    rw [Nat.add_zero,Nat.mul_succ,Nat.mul_comm t (s i)];omega
end
open K1_14 (Equation Jet FX atX)
open Research6966
open _root_.Research6966.NonlinearMarkRows _root_.Research6966.NonlinearMarkDegrees
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds

def fits (s:Side) (P:Equation) := ∀ j i,(P.coeff j).degreeOf i≤s i

theorem plane_cap {P:Equation} {r:ℕ} {s:Side} (a : P.natDegree ≤ r)
    (b : fits s P) : plane P ∈ box FX 0 r s := by
  intro m hm
  have nz : ((Polynomial.C (OdeEmbedding.poly P)).coeff (m none)).coeff m.some ≠ 0 := by
    have eq := optionEquivLeft_coeff_some_coeff_none FX Base m (plane P)
    simpa [plane] using eq.trans_ne (MvPolynomial.mem_support_iff.mp hm)
  have no : m none = 0 := by
    by_contra ng
    exact nz (by simp [Polynomial.coeff_C,ng])
  simp only [no, Polynomial.coeff_C_zero] at nz
  have nz' : (P.coeff (m.some none)).coeff m.some.some≠0 := by
    have eq:=optionEquivLeft_coeff_some_coeff_none FX (Fin 2) m.some (OdeEmbedding.poly P)
    simpa [OdeEmbedding.poly] using eq.trans_ne nz
  have coeff_ne : P.coeff (m.some none)≠0 :=fun eq=>nz' (by rw [eq];simp)
  refine ⟨no.le,by rw [no,zero_add];exact (Polynomial.le_natDegree_of_ne_zero coeff_ne).trans a,?_⟩
  intro i
  exact (MvPolynomial.degreeOf_le_iff.mp (b _ i)) m.some.some (MvPolynomial.mem_support_iff.mpr nz')

theorem cylinder_cap {A B:Equation} {r:ℕ} {s:Side} (ay:A.natDegree≤r) (byD:B.natDegree≤r+1)
    (az:fits s A) (bz:fits s B) :
    cylinder A B ∈ box FX 1 (r+1) s := by
  have z : zz FX ∈ box FX 1 1 0 := by
    rw [mem_box]
    exact ⟨mem_bag.mp (X_mem_restrictWeightAtMost _ _ (le_refl _)),
      mem_bag.mp (X_mem_restrictWeightAtMost _ _ (le_refl _)),
      fun i => mem_bag.mp (X_mem_restrictWeightAtMost _ _ (le_refl _))⟩
  apply Submodule.sub_mem
  · have m := box_mul (plane_cap ay az) z
    apply mem_box.mpr
    obtain ⟨m1,m2,m3⟩ := mem_box.mp m
    exact ⟨by omega,by omega,by simpa using m3⟩
  · obtain ⟨m1,m2,m3⟩ := mem_box.mp (plane_cap byD bz)
    exact mem_box.mpr ⟨by omega,m2,m3⟩

section
open K1 (K I p node)
open K1_14 (Equation L FX atX liftPoly seedEmbedding)
open K1_14_2_4_2 (center eval_center factorial_ne_zero)
open Research6966 Research6966.NonlinearMarkRows Research6966.NonlinearMarkDegrees
open Polynomial Finset
open scoped Polynomial Differential BigOperators
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds

private theorem jet_factor (S:Polynomial K) (j:ℕ) :
    Differential.deriv^[j] (atX S) =
        (j.factorial:FX)*(Polynomial.taylor center (S.map seedEmbedding)).coeff j := by
  rw [show Differential.deriv^[j] (atX S) = atX (Polynomial.derivative^[j] S) from by
    rw [atX,GenericPhysicalCentre.physical_iterate]
    simp [atX,liftPoly]]
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, eval_center]
  have h:=congrFun (Polynomial.factorial_smul_hasseDeriv (R:=K) j) S
  rw [← h, LinearMap.smul_apply]
  simp only [nsmul_eq_mul, atX, liftPoly, Polynomial.map_mul, Polynomial.map_natCast,
    map_mul, map_natCast]

/-- Concrete tests on regular solutions of the original ODE. The number of
Taylor orders used is the degree left after the common agreement nodes. -/
theorem exists_test (sites:Finset I) (recv:I→K) (d t:ℕ) (short:d≤sites.card+t)
    (tame:t<p) {r:ℕ} (rp:1≤r) (A B:Equation)
    (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1) {s:Side} (az:fits s A)
    (bz:fits s B) (i:I) :
    ∃ Q:MvPolynomial (pts 1 r s) FX, Q.totalDegree≤t+1 ∧
      ∀ (z:Fin 2→FX) (S:Polynomial K), (∀ j,Differential.deriv (z j)=0) → S.natDegree≤d →
        (∀ k∈sites,S.eval (K1.node k)=recv k) →
        evaluate z (atX S) A * atX S.derivative = evaluate z (atX S) B →
        evaluate z (atX S) A ≠ 0 →
        (MvPolynomial.aeval (MvPolynomial.monomialPoint (pts 1 r s) (node88 z (atX S))) Q=0 ↔ S.eval (K1.node i)=recv i) := by
  obtain ⟨c,v,interpolate⟩:=P1_7_3.interpolation_weights sites d t short recv (K1.node i)
  let weights (j:Fin (t+1)):=v j/(j.val.factorial:FX)
  let c' := c-seedEmbedding (recv i)
  have bound := test_box rp (plane_cap ay az) (plane_cap byDeg bz) t c' weights
  obtain ⟨Q,hq,eq⟩ := exists_lift r s (t+1) _ bound
  refine ⟨Q,hq,?_⟩
  intro z S fixed deg common law regular
  have dx:Differential.deriv (atX S)=atX S.derivative := by
    rw [atX,GenericPhysicalCentre.physical_poly]
    simp [atX,liftPoly]
  have identity:=interpolate (S.map seedEmbedding) (natDegree_map_le.trans deg)
    (fun k hk=>by rw [Polynomial.eval_map_apply,common k hk])
  rw [Polynomial.eval_map_apply] at identity
  have jets (j:Fin (t+1)) : weights j*Differential.deriv^[j.val] (atX S) =
      v j*(Polynomial.taylor center (S.map seedEmbedding)).coeff j.val := by
    rw [jet_factor,show weights j=v j/(j.val.factorial:FX) from rfl,←mul_assoc]
    rw [div_mul_cancel₀ _ (factorial_ne_zero ((Nat.le_of_lt_succ j.isLt).trans_lt tame))]
  have ode : evaluate z (atX S) A * Differential.deriv (atX S) = evaluate z (atX S) B := by
    rwa [dx]
  have law' : MvPolynomial.eval (node88 z (atX S)) (plane A) * Differential.deriv (atX S) =
      MvPolynomial.eval (node88 z (atX S)) (plane B) := by rwa [plane_eval,plane_eval]
  rw [MvPolynomial.aeval_monomialPoint]
  change MvPolynomial.eval (node88 z (atX S)) (pack FX r s Q) = 0 ↔ _
  rw [eq,test_eval z fixed (atX S) _ _ (plane_flat A) (plane_flat B) law',plane_eval]
  unfold c'
  simp_rw [jets]
  rw [mul_eq_zero,or_iff_right (pow_ne_zero _ regular)]
  rw [← seedEmbedding.injective.eq_iff (a:=S.eval (K1.node i)) (b:=recv i), identity]
  constructor <;> intro h <;> linear_combination h

end

open K1 (K I p node)
open Finset
abbrev Coordinates (r:ℕ) (u:Side) := pts 1 r u → FX

theorem supplies_tests {r d agreement:ℕ} {u:Side} (rp:1≤r) (dp:0<d) (gap:d<agreement) (tame:d<p)
    (A B:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:fits u A) (bz:fits u B)
    (W:Finset (Coordinates r u)) (words:Coordinates r u→Polynomial K)
    (params:Coordinates r u→Fin 2→FX) (received:I→K)
    (original:∀ x∈W,x=monomialPoint (pts 1 r u)
      (node88 (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (fixed:∀ x∈W,∀ j,Differential.deriv (params x j)=0)
    (law:∀ x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative =
      evaluate (params x) (atX (words x)) B)
    (regular:∀ x∈W,evaluate (params x) (atX (words x)) A≠0)
    (enough:∀ x∈W,agreement≤(univ.filter (fun i=> (words x).eval (K1.node i)=received i)).card) :
    AdaptiveIncidence.Tests (ι:=I) W (price (Fintype.card I) d agreement) := by
  apply supplies_from_nodes dp gap W words received distinct degree enough
  intro sites t short td i
  obtain ⟨cut,bound,detect⟩:=exists_test sites received d t short
    (td.trans_lt tame) rp A B ay byDeg az bz i
  refine ⟨cut,bound,?_⟩
  intro x hx common
  have eq:=detect (params x) (words x) (fixed x hx) (degree x hx) common (law x hx) (regular x hx)
  rwa [← original x hx] at eq

theorem count {r d agreement g:ℕ} {u v:Side} (rp:1≤r) (up:∀ i,0<u i) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:fits u A) (bz:fits u B)
    (prime:Prime (cylinder A B)) (an:A≠0) (nonzero:H≠0) (hy:H.natDegree≤g) (hz:fits v H)
    (W:Finset (Coordinates r u)) (words:Coordinates r u→Polynomial K)
    (params:Coordinates r u→Fin 2→FX) (received:I→K)
    (original:∀ x∈W,x=monomialPoint (pts 1 r u)
      (node88 (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (fixed:∀ x∈W,∀ j,Differential.deriv (params x j)=0)
    (law:∀ x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative =
      evaluate (params x) (atX (words x)) B)
    (regular:∀ x∈W,evaluate (params x) (atX (words x)) A≠0)
    (surface:∀ x∈W,evaluate (params x) (atX (words x)) H=0)
    (enough:∀ x∈W,agreement≤(univ.filter (fun i=> (words x).eval (K1.node i)=received i)).card) :
    (W.card:ℚ) ≤ ((rate r u g v:ℕ):ℚ) * price (Fintype.card I) d agreement ^ 2 := by
  classical
  let R:=price (Fintype.card I) d agreement
  have apos : (0:ℚ)<agreement:=by exact_mod_cast dp.trans gap
  have one : 1≤R := by
    change 1≤(Fintype.card I:ℚ)*(d+1)/agreement
    rw [le_div_iff₀ apos,one_mul]
    exact_mod_cast (show agreement≤Fintype.card I*(d+1) from
      possible.trans (Nat.le_mul_of_pos_right _ (by omega)))
  rcases W.eq_empty_or_nonempty with empty|⟨x₀,h₀⟩
  · rw [empty,card_empty,Nat.cast_zero]
    positivity
  let J := cut (cylinder A B) (plane H)
  let M := pack FX r u
  let D := J.comap M
  have actual (x) (hx:x∈W) : node88 (params x) (atX (words x))∈zeroLocus FX J := by
    apply mem_zeroLocus_iff_le_ker_aeval.mpr
    apply sup_le
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      apply RingHom.mem_ker.mpr
      change MvPolynomial.eval (node88 (params x) (atX (words x))) (cylinder A B) = 0
      have dx:Differential.deriv (atX (words x))=atX (words x).derivative := by
        rw [atX,GenericPhysicalCentre.physical_poly]
        simp [atX,K1_14.liftPoly]
      rw [cylinder,map_sub,map_mul,plane_eval,plane_eval,zz,eval_X]
      exact sub_eq_zero.mpr (by change evaluate _ _ A * Differential.deriv (atX (words x)) = _; rw [dx];exact law x hx)
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact RingHom.mem_ker.mpr ((plane_eval (params x) (atX (words x)) H).trans (surface x hx))
  have ndvd := cylinder_ndvd (B:=B) an nonzero
  have sumBound : (∑ Q∈D.minimalPrimesFinset,affineDegree Q)≤((rate r u g v:ℕ):ℚ) :=
    charges prime ndvd rp up (cylinder_cap ay byDeg az bz) (plane_cap hy hz)
  have tests:=supplies_tests rp dp gap tame A B ay byDeg az bz W words params received
    original distinct degree fixed law regular enough
  apply card_le_mul_pow_of_forall_mem_zeroLocus D.minimalPrimesFinset
    (fun Q hQ=>(clean prime ndvd rp up Q hQ).1.le)
    sumBound one W
  · intro x hx
    have on : x∈zeroLocus FX D := by
      intro f hf
      rw [original x hx,aeval_monomialPoint]
      exact actual x hx (M f) hf
    obtain ⟨Q,hQ,yes⟩:=exists_retainedMinimalPrime_of_mem_zeroLocus D 1 x on (by simp)
    exact ⟨Q,Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,yes⟩
  · intro Q hQ
    have : Q.IsPrime := (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime
    rw [K1_11.ncard_inter_filter]
    exact AdaptiveIncidence.prime_count W one tests Q _ (filter_subset _ _)
      (fun x hx=>(mem_filter.mp hx).2)

open K1_14 (FX L Jet Equation atX liftPoly seedEmbedding graphEval jetAt)
open K1_14_3 (Surface ProjectedProduct SeedField)
open Research6966
open _root_.Research6966.PadeNativeQuotient (Native)
open _root_.Research6966.NativeGraphExceptional (den rhs)
open _root_.Research6966.NonlinearMarkRows (evaluate)
open _root_.Research6966.NonlinearMarkDegrees (cap)
open Research6969.NativeSurfaceCount (label label_fixed)
open Finset Polynomial
open scoped Classical BigOperators Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
theorem regular_equation {a₀ : P1.Words} {deleted : Finset I} {maxHeight agreement d:ℕ} {U V:Side}
    {M:P1.ModelAt maxHeight a₀ deleted} {Γ T:Finset K} (F:P1.FamilyAt agreement M Γ)
    (sub:T⊆Γ) {H:Equation} (hn:H≠0)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree) (up:∀ i,0<U i)
    (hU:∀ j, fits U (N.poly.coeff j))
    (hV:fits V H)
    (physical:(131071:ℤ)+M.overhead≤d) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (ode:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (on:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) H=0)
    (regular:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0) :
    (T.card:ℚ) ≤ ((rate (G.graphDegree-1) U H.natDegree V:ℕ):ℚ)*price (Fintype.card I) d agreement^2 := by
  classical
  let r:=G.graphDegree-1
  have rp:1≤r:=by dsimp [r];omega
  have li : Function.Injective M.label := fun x y same=>sub_left_injective (b:=M.shift) same
  let encode (z:K):Coordinates r U:=MvPolynomial.monomialPoint
    (pts 1 r U) (node88 (label (M.label z)) (atX (F.scalar z)))
  have inject : Function.Injective encode := by
    intro z y same
    have eq:=MvPolynomial.monomialPoint_injective (fun i=>single_mem rp up i)
      (show encode z=encode y from same)
    exact li (seedEmbedding.injective (congrFun eq (some (some 0))))
  let W:=T.image encode
  let back:=Function.invFun encode
  have inverse (z:K):back (encode z)=z:=Function.leftInverse_invFun inject z
  have membership {x} (hx:x∈W) : back x∈T ∧ encode (back x)=x := by
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
    rw [inverse]
    exact ⟨hz,rfl⟩
  have fam {x} (hx:x∈W):back x∈Γ:=sub ((membership hx).1)
  obtain ⟨dy,ny⟩:=NativeGraphMarks.equation_degrees N gp
  have hdeg {x} (hx:x∈W) : (F.scalar (back x)).natDegree≤d := by
    rcases (F.mark _ (fam hx)).scalar_degree with zero|bnd
    · simp [zero]
    · change ((F.scalar (back x)).natDegree:ℤ)≤131071+M.overhead at bnd
      omega
  have pr : Prime N.poly := by
    let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Equation)
    let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
    letI : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)
    exact (NativeWitnessBank.irreducible N gp).prime
  have counted:=RectJet92.count rp up dp gap possible tame (den N) (rhs N) H dy
    (ny.trans (by dsimp [r];omega)) (hU 1) (fun i z=>by
      simpa [rhs,Polynomial.coeff_neg] using hU 0 i z)
      (cylinder_prime (NativeGraphMarks.slope_degree N gp) pr)
      (NativeGraphExceptional.den_ne N gp) hn le_rfl hV
    W (fun x=>F.scalar (back x)) (fun x=>label (M.label (back x))) M.word
    (fun _ hx=>(membership hx).2.symm) (by
      intro x hx y hy eq
      have same:=F.distinct (fam hx) (fam hy) eq
      exact (membership hx).2.symm.trans ((congrArg encode same).trans (membership hy).2))
    (fun _ hx=>hdeg hx) (fun _ _=>label_fixed _)
    (fun _ hx=>ode _ ((membership hx).1)) (fun _ hx=>regular _ (membership hx).1)
    (fun _ hx=>on _ ((membership hx).1)) (by
      intro x hx
      let mark:=F.mark _ (fam hx)
      refine mark.bad.agreement.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,mark.scalar_hits i hi⟩)
  rwa [show W.card=T.card from card_image_of_injective _ inject] at counted

theorem price_equation {a₀ : P1.Words} {deleted : Finset I} {maxHeight agreement d:ℕ} {U V:Side}
    {M:P1.ModelAt maxHeight a₀ deleted} {Γ T:Finset K} (F:P1.FamilyAt agreement M Γ)
    (sub:T⊆Γ) {H:Equation} (hn:H≠0)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree) (up:∀ i,0<U i)
    (hU:∀ j, fits U (N.poly.coeff j))
    (hV:fits V H) (small:(2*G.graphDegree-1)*U 0<p)
    (physical:(131071:ℤ)+M.overhead≤d) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (ode:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (on:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) H=0) :
    (T.card:ℚ) ≤ ((2*G.graphDegree-1)*(U 0+p*U 1):ℕ)+
      ((rate (G.graphDegree-1) U H.natDegree V:ℕ):ℚ)*price (Fintype.card I) d agreement^2 := by
  classical
  let ev (z:K):=evaluate (label (M.label z)) (atX (F.scalar z))
  let bad:=T.filter (fun z=>ev z (den N)=0)
  let good:=T\bad
  have goodsub:good⊆T:=sdiff_subset
  have ordinary z (hz:z∈good) : ev z (den N)≠0 :=
    fun zero=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨goodsub hz,zero⟩)
  have li : Function.Injective M.label := fun x y same=>sub_left_injective (b:=M.shift) same
  have badcap:=NativeGraphExceptional.singular_count N gp U (fun j i z=>hU j i z) small bad _ li.injOn
    (fun z=>atX (F.scalar z)) (fun z h=>(mem_filter.mp h).2) (by
      intro z hz
      have eq:=ode z (mem_filter.mp hz).1
      rw [(mem_filter.mp hz).2,zero_mul] at eq
      exact eq.symm)
  have counted:=regular_equation F (goodsub.trans sub) hn N gp nonlinear up hU hV physical dp gap possible tame
    (fun z hz=>ode z (goodsub hz)) (fun z hz=>on z (goodsub hz)) ordinary
  have total:good.card+bad.card=T.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [←total,Nat.cast_add,add_comm (good.card:ℚ)]
  exact add_le_add (by exact_mod_cast badcap) counted


#print axioms price_equation
end Research6969.RectJet92
