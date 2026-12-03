import ProximityPrize.SubmissionLower.CP_LightPacketQuadLaw
import ProximityPrize.SubmissionLower.CP_LightPacketQuadRows
set_option Elab.async false

-- merge9 module CP_LightPacketQuadTariff
section Merged_CP_LightPacketQuadTariff

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Research6977.OrbitBlocks
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1
open scoped Polynomial Classical
private abbrev φ := algebraMap K L
private abbrev σ := frobenius L p
private abbrev τ (n : ℕ) := iterateFrobenius L p n

/-- A block with one fractional-linear residue, uniformly in the labels. -/
private structure Block (Γ : Finset K) (z : K→L) (word : K → Polynomial L) where
  H : Polynomial L
  Q : Polynomial L
  A : Polynomial L
  B : Polynomial L
  monic : H.Monic
  regular : ∀ i,H.eval (nodeL i)≠0
  det : IsCoprime (Q*A) H
  marks : ∀ v∈Γ, IsCoprime (A+C (z v)*B) H ∧ H∣(A+C (z v)*B)*word v+C (z v)*Q
variable {Γ : Finset K} {z : K→L} {word : K → Polynomial L}

private def native {a h u del} (M : P1.ModelAt h u del) (F : P1.FamilyAt a M Γ) :
    Block Γ (fun v => φ (M.label v)) (fun v => liftPoly (F.scalar v)) := by
  let A := M.factor*M.A₀
  let B := M.factor*M.A₁
  have det := (M.offset_reduced.mul_left M.coprime_factor.symm).mul_left M.first_amplitude_unit
  refine ⟨liftPoly M.E,liftPoly M.Q,liftPoly A,liftPoly B,M.E_monic.map φ,?_,?_,?_⟩
  · intro i
    have eq : (liftPoly M.E).eval (nodeL i)=φ (M.E.eval (node i)) := Polynomial.eval_map_apply φ _
    exact eq ▸ (_root_.map_ne_zero φ).mpr (M.E_nodes i)
  · simpa [liftPoly,A,mul_assoc] using det.map (mapRingHom φ)
  · intro v hv
    let m := F.mark v hv
    have eu := M.coprime_factor.symm.mul_left m.pole_unit
    have dv : M.E ∣ (M.factor*M.amplitude v)*F.scalar v+C (M.label v)*M.Q :=
      ⟨M.decoder m.bad,by rw [←m.identity];ring⟩
    have rearrange : (M.factor*M.amplitude v).map φ=liftPoly A+C (φ (M.label v))*liftPoly B := by
      simp [A,B,P1.ModelAt.amplitude,liftPoly,mul_add,mul_left_comm]
    exact ⟨by simpa only [coe_mapRingHom,rearrange,liftPoly] using eu.map (mapRingHom φ),
      by
        rw [←rearrange]
        change M.E.map φ ∣ (M.factor*M.amplitude v).map φ * (F.scalar v).map φ+C (φ (M.label v))*M.Q.map φ
        simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] using Polynomial.map_dvd φ dv⟩

private def conjugate (D : Block Γ z word) (n : ℕ) (fixed : ∀ v∈Γ,(word v).map (τ n)=word v) :
    Block Γ (fun v => τ n (z v)) word := by
  let f := τ n
  refine ⟨D.H.map f,D.Q.map f,D.A.map f,D.B.map f,D.monic.map f,?_,?_,?_⟩
  · intro i
    have fix : f (nodeL i)=nodeL i := by
      have single : σ (nodeL i)=nodeL i := by
        change (φ (node i))^p=φ (node i)
        rw [←map_pow,FrobeniusLocator.Native.native_domain_fixed]
      change τ n _=_
      rw [τ,coe_iterateFrobenius]
      exact Function.iterate_fixed single n
    rw [←fix,eval_map_apply]
    exact (_root_.map_ne_zero f).mpr (D.regular i)
  · simpa using D.det.map (mapRingHom f)
  · intro v hv
    obtain ⟨unit,div⟩ := D.marks v hv
    exact ⟨by simpa using unit.map (mapRingHom f),by simpa [f,fixed v hv] using Polynomial.map_dvd f div⟩

private theorem word_fixed {a h u del} {M : P1.ModelAt h u del} (F : P1.FamilyAt a M Γ)
    (n : ℕ) (v : K) (mem : v∈Γ) : (liftPoly (F.scalar v)).map (τ n)=liftPoly (F.scalar v) := by
  have one : (liftPoly (F.scalar v)).map σ=liftPoly (F.scalar v) := by
    rw [← K1_14.twist_lift];exact congrArg liftPoly (F.mark v mem).scalar_fixed
  induction n with
  | zero => simp [τ]
  | succ n ih =>
    have comp : τ (n+1)=σ.comp (τ n) := by
      ext x;change τ (n+1) x=σ (τ n x)
      rw [τ,τ,coe_iterateFrobenius,coe_iterateFrobenius,Function.iterate_succ_apply']
    rw [comp,←Polynomial.map_map,ih,one]

/-- The physical residue is available with its full multiplicity at every conjugate. -/
theorem conjugate_residue {a h u del Γ} (M : P1.ModelAt h u del) (F : P1.FamilyAt a M Γ)
    (n : ℕ) (z : K) (hz : z∈Γ) :
    let f:=iterateFrobenius L p n
    let t:=f (φ (M.label z))
    (liftPoly M.E).map f ∣
      ((liftPoly (M.factor*M.A₀)).map f+C t*(liftPoly (M.factor*M.A₁)).map f)*liftPoly (F.scalar z)
        +C t*(liftPoly M.Q).map f :=
  ((conjugate (native M F) n (word_fixed F n)).marks z hz).2

theorem conjugate_regular {a h u del Γ} (M : P1.ModelAt h u del) (F : P1.FamilyAt a M Γ)
    (n : ℕ) (z : K) (hz : z∈Γ) :
    let f:=iterateFrobenius L p n
    let t:=f (φ (M.label z))
    IsCoprime ((liftPoly (M.factor*M.A₀)).map f+C t*(liftPoly (M.factor*M.A₁)).map f) ((liftPoly M.E).map f)
      ∧ ∀ i,((liftPoly M.E).map f).eval (nodeL i)≠0 :=
  ⟨((conjugate (native M F) n (word_fixed F n)).marks z hz).1,
    (conjugate (native M F) n (word_fixed F n)).regular⟩

end
end Research6977.OrbitBlocks
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Research6977.RationalOrbitPrice
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1 LineBlocks LineRank LineSource
open CurvatureSquares (Ordinate zView ordEval)
open scoped Polynomial Classical
private abbrev φ := algebraMap K L
def coeff (P : L[X]) (A : L[X]) : Polynomial L[X] := P.map C * C A

def form (A B Q : L[X]) (n d : L[X]) : Raw L :=
  C (coeff d A + coeff n B)*Polynomial.X + C (coeff n Q)

private theorem parameter (P A : L[X]) : (coeff P A).natDegree≤P.natDegree :=
  natDegree_mul_le.trans (by rw [natDegree_C,Nat.add_zero];exact natDegree_map_le)

def equation (A B Q n d : L[X]) (k : ℕ) (hn : n.natDegree≤k) (hd : d.natDegree≤k) :
    Equation L k := by
  refine ⟨form A B Q n d,?_,?_⟩
  · unfold form
    exact (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans natDegree_X_le) (by simp only [natDegree_C];omega))
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj;apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro y
    change ((Bivariate.swap (form A B Q n d)).coeff j).coeff y=_
    rw [CurvatureSquares.coeff_swap]
    have van (P V : L[X]) (cap : P.natDegree≤k) : (coeff P V).coeff j=0 :=
      coeff_eq_zero_of_natDegree_lt (((parameter ..).trans cap).trans_lt hj)
    simp only [form,coeff_add,coeff_C_mul,coeff_X,coeff_C]
    split_ifs <;> simp [van _ _ hd,van _ _ hn]

private theorem coeff_sample (P A : L[X]) (t : L) :
    (coeff P A).eval (C t)=C (P.eval t)*A := by
  simp only [coeff,eval_mul,eval_C,eval_map_apply]

theorem form_sample (A B Q n d : L[X]) (t : L) (S : L[X]) :
    LineContact.sample t S (form A B Q n d)=
      (C (d.eval t)*A+C (n.eval t)*B)*S+C (n.eval t)*Q := by
  simp [form,LineContact.sample,coeff_sample]

end
end Research6977.RationalOrbitPrice
end

section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace Research6977.AffineOrbitPrice
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1 LineRank LineSource
open Lower6960.RetainedCompression (eval_swap)
open CurvatureSquares (Ordinate zView ordEval)
open scoped Polynomial Classical
private abbrev φ := algebraMap K L
private abbrev τ (j : ℕ) := iterateFrobenius L p j
theorem integral (P : LineBlocks.Raw L) (t : L) (S : L[X]) :
    ordEval t S (P.map Bivariate.swap.toRingHom)=LineContact.sample t S P := by
  change ((P.map Bivariate.swap.toRingHom).eval₂ (mapRingHom (evalRingHom t)) S)=_
  rw [eval₂_map]
  have eq : (mapRingHom (evalRingHom t)).comp (Bivariate.swap (R:=L).toRingHom)=evalRingHom (C t) := by
    apply RingHom.ext;intro a
    change (Bivariate.swap a).map (evalRingHom t)=a.eval (C t)
    simpa only [Bivariate.swap_swap_apply] using (eval_swap (Bivariate.swap a) t).symm
  rw [eq];rfl

end
end Research6977.AffineOrbitPrice
end

section
set_option Elab.async false
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Research6975.PoleHeight
noncomputable section
open Polynomial
open P1 (K)
theorem scalar_degree_at {A cap u del} (M : P1.ModelAt cap u del) {Γ} (F : P1.FamilyAt A M Γ)
    (ell : ℕ) (upper : M.overhead ≤ ell) {γ : K} (mem : γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + ell := by
  rcases (F.mark γ mem).scalar_degree with hz | hd
  · simp [hz]
  · change ((F.scalar γ).natDegree : ℤ) ≤ 131071 + M.overhead at hd
    omega

end
end Research6975.PoleHeight
end

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace Research6977.LineTariff
noncomputable section
open Finset Polynomial
open K1 (K p I)
open K1_14 (L FX liftPoly)
open CurvatureSquares (Ordinate Bi zView zView_inj coeff_caps ordEval)
open Lower6960
open RetainedCompression (specialize incl MarkedFiber eval_swap)
open RetainedShortening (Word)
open Checkpoint.DirectionalPrice (agreement wordDegree rate)
open scoped Polynomial Classical

private abbrev height (c : Bi L) := (Bivariate.swap c).natDegree
private abbrev read (z : L) : Bi L →+* L[X] := mapRingHom (evalRingHom z)

private theorem zeros (c : Bi L) (cn : c≠0) (T : Finset K) (t : K→L)
    (inj : Function.Injective t) (vanish : ∀ x∈T,read (t x) c=0) : T.card≤height c := by
  let pt (x : K) := C (t x)
  have one : Function.Injective pt := C_injective.comp inj
  rw [←card_image_of_injective T one]
  apply Polynomial.card_le_degree_of_subset_roots
  intro z hz
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
  exact (mem_roots ((map_ne_zero_iff _ Bivariate.swap.injective).mpr cn)).mpr
    ((eval_swap c _).trans (vanish x hx))

private def disc (Q : Ordinate) : Bi L := Q.resultant Q.derivative Q.natDegree (Q.natDegree-1)

private theorem disc_nonzero (Q : Ordinate) (ir : Irreducible Q) (pos : 0<Q.natDegree)
    (tame : Q.natDegree<p) : disc Q≠0 := by
  let j := algebraMap (Bi L) (FractionRing (Bi L))
  let : CharP (FractionRing (Bi L)) p := charP_of_injective_ringHom
    (((j.comp Polynomial.C).comp Polynomial.C).comp (algebraMap K L)).injective p
  have deg := natDegree_map_eq_of_injective (IsFractionRing.injective (Bi L) (FractionRing (Bi L))) Q
  have irr : Irreducible (Q.map j) :=
    (ir.isPrimitive pos.ne').irreducible_iff_irreducible_map_fraction_map.mp ir
  apply resultant_derivative_ne_zero_of_separable_map_fractionField (K:=FractionRing (Bi L)) Q
  exact (separable_iff_derivative_ne_zero irr).mpr
    (CurvatureSquares.derivative_ne_zero_of_natDegree_pos_lt_char p _ (deg ▸ pos) (deg ▸ tame))

private theorem disc_height (Q : Ordinate) : height (disc Q)≤(2*Q.natDegree-1)*(zView Q).natDegree := by
  let f := Bivariate.swap (R:=L).toRingHom
  let u := (zView Q).natDegree
  have cap (i : ℕ) : ((Q.map f).coeff i).natDegree≤u := by
    rw [coeff_map];exact (coeff_caps Q i).2
  change (f (Q.resultant Q.derivative Q.natDegree (Q.natDegree-1))).natDegree≤_
  rw [←resultant_map_map,←derivative_map]
  apply (natDegree_resultant_le_of_coeff_natDegree_le _ _ _ _ u u cap (fun i => ?_)).trans
  · rw [←Nat.add_mul];exact Nat.mul_le_mul_right _ (by omega)
  · rw [coeff_derivative,mul_comm,show ((i:L[X][X])+1)=C ((i:L[X])+1) by simp]
    exact (natDegree_C_mul_le ..).trans (cap _)

private def fee (n : ℕ) := rate n+(2*n-1)
private theorem positive_fee {n : ℕ} (lo : 3≤n) : 1≤fee n := by unfold fee;omega

private theorem irreducible_price {s:K→K[X]} {T:Finset K} (t:K→L) (inj:Function.Injective t)
    (Q:Ordinate) (ir:Irreducible Q) (n:ℕ) (lo:3≤n) (hi:n<K1.p) (deg:Q.natDegree≤n)
    (roots:∀ x∈T,ordEval (t x) (liftPoly (s x)) Q=0)
    (pay:∀ U⊆T,(∀ x∈U,MarkedFiber Q (t x) (liftPoly (s x))) →
      U.card≤rate n*(zView Q).natDegree+(n-1)*Q.natDegree):
    T.card≤fee n*(zView Q).natDegree+(n-1)*Q.natDegree:=by
  by_cases zero : Q.natDegree=0
  · have cn : Q.coeff 0≠0 := by simpa only [←coeff_natDegree,zero] using leadingCoeff_ne_zero.mpr ir.ne_zero
    have cost := zeros (Q.coeff 0) cn T t inj (by
      intro x hx
      have h := roots x hx
      rw [eq_C_of_natDegree_eq_zero zero] at h
      change (C (Q.coeff 0)).eval₂ (read (t x)) (liftPoly (s x))=0 at h
      rwa [eval₂_C] at h)
    exact (cost.trans (coeff_caps Q 0).2).trans ((Nat.le_mul_of_pos_left _ (positive_fee lo)).trans (Nat.le_add_right ..))
  let B := T.filter (fun x=>read (t x) (disc Q)=0)
  let S := T\B
  have positive := Nat.pos_of_ne_zero zero
  have bn := disc_nonzero Q ir positive (deg.trans_lt hi)
  have bad := (zeros (disc Q) bn B t inj (fun _ hx=>(mem_filter.mp hx).2)).trans (disc_height Q)
  have sub : S⊆T := sdiff_subset
  have marks (x : K) (hx : x∈S) : MarkedFiber Q (t x) (liftPoly (s x)) := by
    have safe : read (t x) (disc Q)≠0 := fun h=>(mem_sdiff.mp hx).2 (mem_filter.mpr ⟨sub hx,h⟩)
    have fsafe : (incl.comp (read (t x))) (disc Q)≠0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective L[X] FX)).mpr safe
    refine ⟨natDegree_map_eq_of_resultant_derivative_padded_ne_zero (read (t x)) Q le_rfl safe,?_,?_⟩
    · simpa only [specialize,Polynomial.map_map] using
        separable_map_of_resultant_derivative_padded_ne_zero (incl.comp (read (t x))) Q le_rfl positive fsafe
    · rw [specialize,eval_map];exact roots x (sub hx)
  have good := pay S sub marks
  have cost := Nat.add_le_add good (bad.trans (Nat.mul_le_mul_right _ (show 2*Q.natDegree-1≤2*n-1 by omega)))
  rw [show S.card+B.card=T.card from card_sdiff_add_card_eq_card (filter_subset ..)] at cost
  unfold fee;rw [Nat.add_mul];omega

/-- An ordinate through the words suffices. Vertical factors, repeated global
factors and inseparable specializations are charged inside the stated price. -/
theorem priceOfMarked {s:K→K[X]} {T:Finset K} (t:K→L) (inj:Function.Injective t)
    (Q:Ordinate) (qn:Q≠0) (n:ℕ) (lo:3≤n) (hi:n<K1.p) (deg:Q.natDegree≤n)
    (roots:∀ x∈T,ordEval (t x) (liftPoly (s x)) Q=0)
    (pay:∀ U⊆T,∀ H:Ordinate,Irreducible H → H.natDegree≤n → (∀ x∈U,MarkedFiber H (t x) (liftPoly (s x))) →
      U.card≤rate n*(zView H).natDegree+(n-1)*H.natDegree):
    T.card≤(rate n+(2*n-1))*(zView Q).natDegree+(n-1)*Q.natDegree:=by
  change T.card≤fee n*(zView Q).natDegree+(n-1)*Q.natDegree
  induction Q using WfDvdMonoid.induction_on_irreducible generalizing T with
  | zero => contradiction
  | unit Q unit =>
    have empty : T=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
      (unit.map (ordEval (t x) (liftPoly (s x)))).ne_zero (roots x hx))
    simp [empty]
  | mul Q P nz ir ih =>
    let U := T.filter fun x=>ordEval (t x) (liftPoly (s x)) Q=0
    let V := T\U
    have us : U⊆T := filter_subset ..
    have vs : V⊆T := sdiff_subset
    rw [natDegree_mul ir.ne_zero nz] at deg
    have regular := ih nz (by omega) (fun x hx=>(mem_filter.mp hx).2) (fun U hu=>pay U (hu.trans us))
    have residual := irreducible_price t inj P ir n lo hi (by omega) (by
      intro x hx
      have hit:=roots x (vs hx)
      rw [map_mul,mul_eq_zero] at hit
      exact hit.resolve_right (fun h=>(mem_sdiff.mp hx).2 (mem_filter.mpr ⟨vs hx,h⟩))) (fun S ss=>pay S (ss.trans vs) P ir (by omega))
    change U.card≤_ at regular
    change V.card≤_ at residual
    have total := card_sdiff_add_card_eq_card us
    change V.card+U.card=T.card at total
    rw [map_mul,natDegree_mul ((map_ne_zero_iff _ zView_inj).mpr ir.ne_zero)
      ((map_ne_zero_iff _ zView_inj).mpr nz),natDegree_mul ir.ne_zero nz,Nat.mul_add,Nat.mul_add (n-1)]
    omega

theorem price {w : I→K} {s : K→K[X]} {T : Finset K}
    (words : Word agreement wordDegree w s T) (t : K→L) (inj : Function.Injective t)
    (Q : Ordinate) (qn : Q≠0) (n : ℕ) (lo : 3≤n) (hi : n<48)
    (deg : Q.natDegree≤n) (roots : ∀ x∈T,ordEval (t x) (liftPoly (s x)) Q=0) :
    T.card≤(rate n+(2*n-1))*(zView Q).natDegree+(n-1)*Q.natDegree := by
  apply priceOfMarked t inj Q qn n lo (hi.trans (by decide)) deg roots
  intro U sub H ir degree marks
  let W:Word agreement wordDegree w s U:=⟨words.distinct.mono sub,fun z hz=>words.degree z (sub hz),fun z hz=>words.hits z (sub hz)⟩
  exact Checkpoint.DirectionalPrice.factor W t inj ir n lo (hi.trans (by decide)) degree marks

end
end Research6977.LineTariff
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
namespace Research6977.MixedContact
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1 LineBlocks LineRank LineContact LineSource AlternativeSource
open CurvatureSquares (Ordinate zView ordEval)
open Research6975.HighPoleChart
open scoped Polynomial Classical
private abbrev φ := algebraMap K L
private abbrev τ (j : ℕ) := iterateFrobenius L p j
private abbrev graph := (K1_14.frobeniusGraph (F:=L) p).toRingHom

theorem direction_at (cfg : ContactBasis.Shape) (u : ℕ) (en : u<p) (axis : u+p*u≤cfg.δ) (A B : Law L) (x w : L) (sa : seedCap A u) (sb : seedCap B u)
    (j : ℕ) (low : ∀ i<j, SingularRay.term A x w i=0 ∧ SingularRay.term B x w i=0)
    (live : SingularRay.symbol A B x w j≠0) (slopeDeg : (SingularRay.symbol A B x w j).degreeOf 0≤cfg.q) :
    ∃ D : ContactBasis.Direction L cfg, ∀ (z:K) (S:L[X]), S.eval x=w →
      atWord (seedPair z) S A * S.derivative = atWord (seedPair z) S B →
      (D.poly.map (evalRingHom (φ z))).eval (S.derivative.eval x) = 0 := by
  let P := SingularRay.symbol A B x w j
  let V := MvPolynomial.finSuccEquiv L 2 P
  have nonzero : V≠0 := (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv L 2).injective).mpr live
  have lim := SingularRay.bounds A B x w j u (max (A.natDegree+1) B.natDegree) sa sb (le_max_left ..) (le_max_right ..)
  have coeff (j:ℕ) (i:Fin 2) : (V.coeff j).degreeOf i≤u :=
    (MvPolynomial.degreeOf_coeff_finSuccEquiv P i j).trans (lim.2 i)
  have nz : V.map graph≠0 := by
    intro h
    have eq:=congrArg (fun G : ContactBasis.Bi L => G.coeff V.natDegree) h
    change (V.map graph).coeff V.natDegree=(0:ContactBasis.Bi L).coeff V.natDegree at eq
    rw [coeff_map,coeff_zero] at eq
    exact K1_14.frobeniusGraph_ne_zero p (by decide) _ (show V.coeff V.natDegree ≠ 0 by simpa using leadingCoeff_ne_zero.mpr nonzero)
      ((coeff _ 0).trans_lt en) eq
  have width : (Bivariate.swap (V.map graph)).natDegree ≤ cfg.δ := by
    apply natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
    apply AddMonoidAlgebra.ext;apply DFunLike.ext;intro j
    rw [CurvatureSquares.coeff_swap, coeff_map, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((K1_14.frobeniusGraph_degree p u u _ (coeff j 0) (coeff j 1)).trans_lt
      (axis.trans_lt hi))
  refine ⟨⟨V.map graph,nz,natDegree_map_le.trans ((MvPolynomial.natDegree_finSuccEquiv P).le.trans slopeDeg),width⟩,?_⟩
  intro z S val law
  let a:=φ z
  let slope:=S.derivative.eval x
  let v:Fin 3→L:=Fin.cases slope (seedPair z)
  have eq:(evalRingHom a).comp graph=MvPolynomial.eval (seedPair z) := by
    apply MvPolynomial.ringHom_ext
    · intro c;simp [graph,K1_14.frobeniusGraph]
    · intro j;fin_cases j <;> simp [graph,K1_14.frobeniusGraph,seedPair,a]
  have read:=RemoteProjection.pair_read P v
  have vec : v ∘ Fin.succ=seedPair z := by funext j; rfl
  rw [vec] at read
  change ((V.map graph).map (evalRingHom a)).eval slope=0
  rw [Polynomial.map_map,eq,eval_map]
  exact read.trans (SingularRay.constraint A B x w _ S j val law low)


/-- A two-pole interpolation row with the prescribed local orders yields
an integral ordinate on every marked word. The bonus sites can be used
by any source that supplies the node divisibilities. -/
theorem ordinate_of_row {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (sub:T⊆Γ) (_hi:M.overhead≤2328) (J:Finset I) (baseOrder bonus capY widthT:ℕ)
    (source:∀ bs:(i:Fin 2)→WeightedPole L M.E.natDegree (weight i),
      ∃ src:Coeffs L capY widthT (fun j=>baseOrder*179720+bonus*J.card+2*M.E.natDegree*capY-(131071+M.overhead.toNat)*j.val),
        row src≠0 ∧
        (∀ z (hz:z∈T) i,(Polynomial.X-C (nodeL i))^((if i∈(F.mark z (sub hz)).bad.support then baseOrder else 0)+(if i∈J then bonus else 0)) ∣
          sample (φ (M.label z)) (liftPoly (F.scalar z)) (row src)) ∧
        (∀ i t S,(bs i).E∣sample t S (bs i).eqn.form → (bs i).E^capY∣sample t S (row src))) :
    ∃ P:Ordinate,P≠0 ∧ P.natDegree≤capY ∧ (zView P).natDegree≤widthT ∧
      ∀ z∈T,ordEval (φ (M.label z)) (liftPoly (F.scalar z)) P=0 := by
  let t (z:K):=φ (M.label z)
  let g (i:Fin 2) (f:K[X]):=(liftPoly f).map (τ i.val)
  let A₁ (i:Fin 2):=g i (M.factor*M.A₀)
  let B₁ (i:Fin 2):=g i (M.factor*M.A₁)
  let Q₁ (i:Fin 2):=g i M.Q
  let n (i:Fin 2):=(Polynomial.X:L[X])^(weight i)
  have ndeg (i:Fin 2):(n i).natDegree≤weight i := by simp [n]
  let eqn₁ (i:Fin 2):=RationalOrbitPrice.equation (A₁ i) (B₁ i) (Q₁ i) (n i) 1 (weight i) (ndeg i) (by simp)
  let bs (i:Fin 2):WeightedPole L M.E.natDegree (weight i):={
    E:=g i M.E
    monic:=(M.E_monic.map φ).map _
    degree:=by simp [g,liftPoly]
    eqn:=eqn₁ i
    regular:=by
      apply cancel_coeff _ _ 1 0
      have cop:IsCoprime (A₁ i) (g i M.E):=
        ((M.coprime_factor.symm.mul_left M.first_amplitude_unit).map (mapRingHom φ)).map (mapRingHom (τ i.val))
      change IsCoprime (((RationalOrbitPrice.form (A₁ i) (B₁ i) (Q₁ i) (n i) 1).coeff 1).coeff 0) _
      have eq:(n i).eval 0=0:=by fin_cases i <;> simp [n,weight]
      have eq₀:(n i).coeff 0=0:=(coeff_zero_eq_eval_zero _).trans eq
      simpa [RationalOrbitPrice.form,RationalOrbitPrice.coeff,eq₀] using cop }


  obtain ⟨src,live,nodes,poles⟩:=source bs
  let P:Ordinate:=(row src).map Bivariate.swap.toRingHom
  have pn:P≠0:=(Polynomial.map_ne_zero_iff Bivariate.swap.injective).mpr live
  have shape:=row_caps src
  have sd:(zView P).natDegree≤widthT := by
    change (Bivariate.swap (((row src).map Bivariate.swap.toRingHom).map Bivariate.swap.toRingHom)).natDegree≤_
    have eq:(Bivariate.swap (R:=L).toRingHom).comp Bivariate.swap.toRingHom=RingHom.id _ := by
      apply RingHom.ext;intro a;exact Bivariate.swap_swap_apply a
    rw [Polynomial.map_map,eq,Polynomial.map_id];exact shape.2
  have roots (z:K) (hz:z∈T):ordEval (t z) (liftPoly (F.scalar z)) P=0 := by
    rw [show P=(row src).map Bivariate.swap.toRingHom from rfl,AffineOrbitPrice.integral]
    let S:=liftPoly (F.scalar z)
    let Q:=sample (t z) S (row src)
    let U:=(F.mark z (sub hz)).bad.support
    let ord (i:I):=(if i∈U then baseOrder else 0)+(if i∈J then bonus else 0)
    let D (i:I):=Polynomial.X-C (nodeL i)
    have nodeDiv (i:I):(D i)^(ord i)∣Q:=nodes z hz i
    have poleDiv (i:Fin 2):(bs i).E^capY∣Q := by
      apply poles;change (g i M.E)∣sample (t z) S (RationalOrbitPrice.form ..)
      rw [RationalOrbitPrice.form_sample]
      have eq:(n i).eval (t z)=τ i.val (t z) := by fin_cases i <;> simp [n,weight,τ,frobenius_def]
      simpa only [eval_one,map_one,one_mul,eq] using OrbitBlocks.conjugate_residue M F i.val z (sub hz)
    let nod:=∏ i,(D i)^(ord i)
    let pol:=∏ i,(bs i).E^capY
    have dis:Pairwise (fun i j:Fin 2=>IsCoprime (bs i).E (bs j).E) := by
      have adj:IsCoprime (liftPoly M.E) ((liftPoly M.E).map (τ 1)) := by
        rw [τ,iterateFrobenius_one,←K1_14.twist_lift];exact M.adjacent_coprime.map (mapRingHom φ)
      intro i j ne;fin_cases i <;> fin_cases j <;> first | exact False.elim (ne rfl) | simpa [bs,g,τ] using adj | simpa [bs,g,τ] using adj.symm
    have nd:nod∣Q := Fintype.prod_dvd_of_coprime (fun i j ne=>
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ((φ.injective.comp node.injective).ne ne)).isUnit).pow) nodeDiv
    have pd:pol∣Q := Fintype.prod_dvd_of_coprime (fun _ _ ne=>(dis ne).pow) poleDiv
    have cp:IsCoprime pol nod := by
      apply IsCoprime.prod_left;intro i _
      apply IsCoprime.prod_right;intro j _
      exact ((irreducible_X_sub_C (nodeL j)).coprime_iff_not_dvd.mpr
        (fun div=>(OrbitBlocks.conjugate_regular M F i.val z (sub hz)).2 j (dvd_iff_isRoot.mp div))).symm.pow
    let W:=baseOrder*179720+bonus*J.card+2*M.E.natDegree*capY
    have degreeQ:Q.degree<W := sample_degree_clipped src (t z) S _ W (natDegree_map_le.trans
      (Research6975.PoleHeight.scalar_degree_at M F M.overhead.toNat (by omega) (sub hz))) (fun _=>rfl)
    have wsum:(∑ i,ord i)=baseOrder*U.card+bonus*J.card := by
      simp [ord,Finset.sum_add_distrib,Finset.sum_ite_mem,Nat.mul_comm]
    have hm:pol.Monic:=monic_prod_of_monic _ _ (fun i _=>(bs i).monic.pow _)
    have nm:nod.Monic:=monic_prod_of_monic _ _ (fun i _=>(monic_X_sub_C _).pow _)
    have dp:(pol*nod).natDegree=2*(capY*M.E.natDegree)+(baseOrder*U.card+bonus*J.card) := by
      rw [natDegree_mul hm.ne_zero nm.ne_zero]
      have pp:=natDegree_prod_of_monic univ (fun i=>(bs i).E^capY) (fun i _=>(bs i).monic.pow _)
      have nn:=natDegree_prod_of_monic univ (fun i=>(D i)^(ord i)) (fun i _=>(monic_X_sub_C _).pow _)
      dsimp only [pol,nod];rw [pp,nn];simpa [natDegree_pow,WeightedPole.degree,D] using congrArg (2*(capY*M.E.natDegree)+·) wsum
    by_contra ne
    change Q≠0 at ne
    rw [degree_eq_natDegree ne] at degreeQ
    have upper:Q.natDegree<W:=by exact_mod_cast degreeQ
    have lower:=natDegree_le_of_dvd (cp.mul_dvd pd nd) ne
    rw [dp] at lower
    have ah:179720≤U.card:=(F.mark z (sub hz)).bad.agreement
    apply (Nat.not_lt_of_ge lower)
    exact upper.trans_le (by dsimp only [W]; nlinarith only [Nat.mul_le_mul_left baseOrder ah])
  exact ⟨P,pn,natDegree_map_le.trans shape.1,sd,roots⟩

/-- The two kinds of local information can come from any native law. -/
theorem of_local_nodes {extraY : ℕ} (cfg : MixedContactSource.Shape extraY) (minJ:3≤cfg.J) (maxJ:cfg.J<48) {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (sub:T⊆Γ) (_lo:2295≤M.overhead) (hi:M.overhead≤2328)
    (J : Finset I)
    (G : J → Equation L cfg.axis extraY)
    (cancel : ∀ i P, phys (Polynomial.X-C (nodeL i.val)) ∣ (G i).form*P → phys (Polynomial.X-C (nodeL i.val)) ∣ P)
    (miss : ∀ i z, z∈T → (F.scalar z).eval (node i.val) ≠ M.word i.val →
      Polynomial.X-C (nodeL i.val) ∣ sample (φ (M.label z)) (liftPoly (F.scalar z)) (G i).form)
    (active : Finset (univ\J : Finset I)) (dir : active → ContactBasis.Direction L cfg.toShape)
    (budget : Module.finrank L (MixedContactSource.Outputs cfg L J (univ\J : Finset I) M.E.natDegree) <
      Module.finrank L (MixedContactSource.Inputs cfg L J (univ\J : Finset I) active J.card M.overhead.toNat M.E.natDegree))
    (observed : ∀ i z, z∈T → (F.scalar z).eval (node i.val.val)=M.word i.val.val →
      ((dir i).poly.map (evalRingHom (φ (M.label z)))).eval ((liftPoly (F.scalar z)).derivative.eval (nodeL i.val.val))=0) :
    T.card≤(Checkpoint.DirectionalPrice.rate cfg.J + (2*cfg.J-1))*cfg.U+(cfg.J-1)*cfg.J := by
  classical
  let O:=univ\J
  let t (z:K):=φ (M.label z)
  have inject:Function.Injective t:=fun _ _ eq=>sub_left_inj.mp (φ.injective eq)
  obtain ⟨P,pn,py,sd,roots⟩:=ordinate_of_row M F T sub hi J cfg.toShape.order cfg.extra cfg.J cfg.U (by
    intro bs
    obtain ⟨src,live,yes,no,rest,poles⟩:=MixedContactSource.exists_row cfg J.card M.overhead.toNat M.E.natDegree active budget (fun i:J=>nodeL i.val) (fun i:J=>φ (M.word i.val))
      (fun i:O=>nodeL i.val) (fun i:O=>φ (M.word i.val)) G cancel dir bs
    refine ⟨src,live,?_,poles⟩
    intro z hz i
    let S:=liftPoly (F.scalar z)
    let Q:=sample (t z) S (row src)
    let U:=(F.mark z (sub hz)).bad.support
    let ord (i:I):=(if i∈U then cfg.toShape.order else 0)+(if i∈J then cfg.extra else 0)
    let D (i:I):=Polynomial.X-C (nodeL i)
    have zval (i:I) (hit:(F.scalar z).eval (node i)=M.word i):S.eval (nodeL i)=φ (M.word i) :=
      (Polynomial.eval_map_apply φ _).trans (congrArg φ hit)
    change (D i)^(ord i)∣Q
    have nodeDiv (i:I):(D i)^(ord i)∣Q := by
      by_cases j:i∈J
      · by_cases h:i∈U
        · simp only [ord,ite_eq_left h,ite_eq_left j];exact yes ⟨i,j⟩ _ _ (zval i ((F.mark z (sub hz)).scalar_hits i h))
        · simp only [ord,ite_eq_right h,ite_eq_left j,Nat.zero_add]
          by_cases extra:(F.scalar z).eval (node i)=M.word i
          · exact (pow_dvd_pow (D i) (Nat.le_add_left cfg.extra cfg.toShape.order)).trans (yes ⟨i,j⟩ _ _ (zval i extra))
          · exact no ⟨i,j⟩ _ _ (miss ⟨i,j⟩ z hz extra)
      · by_cases h:i∈U
        · simp only [ord,ite_eq_left h,ite_eq_right j,Nat.add_zero]
          let i₀ : O := ⟨i,mem_sdiff.mpr ⟨mem_univ _,j⟩⟩
          have value := (F.mark z (sub hz)).scalar_hits i h
          exact rest i₀ _ _ (zval i value) (fun hi=>observed ⟨i₀,hi⟩ z hz value)
        · simp [ord,h,j]
    exact nodeDiv i)
  have words : RetainedShortening.Word 179720 133399 M.word F.scalar T :=
    ⟨F.distinct.mono sub,fun z hz=>Research6975.PoleHeight.scalar_degree_at M F 2328 (by omega) (sub hz),fun z hz=>by
      let m:=F.mark z (sub hz);exact ⟨m.bad.support,m.bad.agreement,m.scalar_hits⟩⟩
  have bill:=LineTariff.price words t inject P pn cfg.J minJ maxJ py roots
  exact bill.trans (Nat.add_le_add (Nat.mul_le_mul_left _ sd) (Nat.mul_le_mul_left _ py))


end
end Research6977.MixedContact
end

end Merged_CP_LightPacketQuadTariff

-- merge9 module CP_LightPacketQuadratic
section Merged_CP_LightPacketQuadratic

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

namespace Checkpoint.LightPacketQuadratic
noncomputable section

open Finset Polynomial
open K1 (K I p node)
open K1_14 (Jet L jetAt liftPoly)
open K1_14_1 (nodeL CRTLift PoleData evaluated MarkResidues)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Research6975.HighPoleChart
open Research6977
open Research6977.SingularRay (Usable term)
open Research6977.AlternativeSource (NodeAux order weight)
open Research6977.LineRank (Box Layers)
open Research6977.LineSource (Coeffs dimLT)
open scoped Polynomial Classical

private def seedBound (wide : Bool) : ℕ := if wide then 147 else 80
private def parameterBound (wide : Bool) : ℕ := if wide then 1460000000000 else 730000000000
private def wordBound (wide : Bool) : ℕ := 866*parameterBound wide+90
private abbrev cfg (wide : Bool) : MixedContactSource.Shape :=
  ⟨⟨2,3,10,parameterBound wide,seedBound wide*(p+1),by decide,by cases wide <;> decide⟩,
    2,by cases wide <;> decide,by cases wide <;> decide,by cases wide <;> decide⟩

private abbrev narrowRow : MixedContactSource.Shape :=
  ⟨⟨2,3,10,730000000000,80*(p+1),by decide,by decide⟩,2,by decide,by decide,by decide⟩
private abbrev wideRow : MixedContactSource.Shape :=
  ⟨⟨2,3,10,1460000000000,147*(p+1),by decide,by decide⟩,2,by decide,by decide,by decide⟩

private theorem budget (wide : Bool) {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ] (r h e : ℕ)
    (active : Finset κ) (size : Fintype.card ι = r) (other : Fintype.card κ + r = 262144)
    (num : Fintype.card κ ≤ active.card) (lo : 2295 ≤ h) (en : h ≤ e) :
    Module.finrank k (MixedContactSource.Outputs (cfg wide) k ι κ e) <
      Module.finrank k (MixedContactSource.Inputs (cfg wide) k ι κ active r h e) := by
  have pos := card_le_univ active
  cases wide
  case' false =>
    change Module.finrank k (MixedContactSource.Outputs narrowRow k ι κ e) <
      Module.finrank k (MixedContactSource.Inputs narrowRow k ι κ active r h e)
  case' true =>
    change Module.finrank k (MixedContactSource.Outputs wideRow k ι κ e) <
      Module.finrank k (MixedContactSource.Inputs wideRow k ι κ active r h e)
  all_goals simp only [MixedContactSource.Outputs,MixedContactSource.Inputs,MixedContactSource.Source,MixedContactSource.Read,
    NodeAux,Layers,Box,Coeffs,ContactBasis.Witness,
    Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,dimLT,sum_const,card_univ,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul,mul_one,size]
  all_goals simp only [MixedContactSource.Shape.axis,MixedContactSource.width,order,narrowRow,wideRow,ContactBasis.Shape.order,ContactBasis.Shape.top,
    Nat.reduceAdd,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_unique,Finset.sum_singleton]
  all_goals simp only [show (default:Fin 1)=0 from rfl,show weight 0=1 from rfl,show weight (Fin.succ (0:Fin 1))=2130706433 from rfl,
    show p=2130706433 from rfl,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.mul_one,Nat.mul_assoc,Nat.cast_id,Nat.cast_ofNat,Nat.mul_zero,Nat.zero_mul,Nat.sub_zero]
  all_goals simp only [Fin.val_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.mul_zero,Nat.zero_mul,Nat.sub_zero] at *
  all_goals omega

private theorem price_law (wide : Bool) {top : ℕ} {u : P1.Words} {del : Finset I} {Γ : Finset K}
    (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (T : Finset K) (sub : T⊆Γ)
    (lo : 2295≤M.overhead) (hi : M.overhead≤2328) (A B : Law L)
    (sa : seedCap A (seedBound wide)) (sb : seedCap B (seedBound wide)) (ya : A.natDegree≤1) (yb : B.natDegree≤2)
    (primitive : ∀ x : L, atCentre x A≠0 ∨ atCentre x B≠0)
    (law : ∀ z∈T, jetAt (Research6975.HighCommonFactor.native A B) (M.label z) (F.scalar z)=0) :
    T.card≤wordBound wide := by
  let φ := algebraMap K L
  let J := univ.filter fun i : I => ¬Usable A B (nodeL i) (φ (M.word i))
  let O := univ\J
  let active : Finset O := univ
  have rad (i : J) : ¬Usable A B (nodeL i.val) (φ (M.word i.val)) :=
    (mem_filter.mp i.property).2
  have regular (i : active) : Usable A B (nodeL i.val.val) (φ (M.word i.val.val)) := by
    by_contra no
    exact (mem_sdiff.mp i.val.property).2 (mem_filter.mpr ⟨mem_univ _,no⟩)
  have atDeep (i : J) := DeepFiber.alternative_with (seedBound wide) (by cases wide <;> decide) M F T A B i.val 1 ya yb sb
    (primitive _) (RadialTemplate.first (rad i)) (rad i) law
  choose G cancel miss using atDeep
  have atRegular (i : active) := regular i
  choose D atNode using fun i : active => MixedContact.direction_at (cfg wide).toShape (seedBound wide)
    (by cases wide <;> decide) (by cases wide <;> decide) A B (nodeL i.val.val) (φ (M.word i.val.val)) sa sb
    (atRegular i).choose (atRegular i).choose_spec.1 (atRegular i).choose_spec.2
    ((SingularRay.bounds A B _ _ (atRegular i).choose (seedBound wide) 2 sa sb (by omega) yb).1)
  have total : Fintype.card O + J.card = 262144 := by
    simp only [O,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact Nat.sub_add_cancel (show J.card ≤ 262144 by simpa using card_le_univ J)
  have enough := budget wide (k:=L) (ι:=J) J.card M.overhead.toNat M.E.natDegree active
    (Fintype.card_coe J) total (by simp [active]) (by omega)
    (by unfold P1.ModelAt.overhead; omega)
  have paid := MixedContact.of_local_nodes (cfg wide) (by cases wide <;> decide) (by cases wide <;> decide) M F T sub lo hi J G
    cancel miss active D enough (fun i z hz hit => atNode i (M.label z) (liftPoly (F.scalar z))
      ((Polynomial.eval_map_apply φ _).trans (congrArg φ hit))
      ((Research6975.HighCommonFactor.native_law ..).mp (law z hz)))
  exact paid.trans (by cases wide <;> decide +kernel)

/-- Count the actual roots of the chosen linear-slope quadratic on the
69.71 marked family, using a degree-ten integral ordinate. -/
theorem price {top : ℕ} {u : P1.Words} {del : Finset I} {Γ : Finset K}
    (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (T : Finset K) (sub : T⊆Γ)
    (lo : 2295≤M.overhead) (hi : M.overhead≤2328) (G : Jet)
    (slope : G.natDegree=1) (quadratic : jetDegree G≤2) (seed : seedDegree G≤80)
    (roots : ∀ z∈T, jetAt G (M.label z) (F.scalar z)=0) : T.card≤632180000000090 := by
  obtain ⟨A,B,sa,sb,ya,yb,primitive,transfer⟩ :=
    ClearedContact.representation G slope 2 80 quadratic seed
  exact price_law false M F T sub lo hi A B sa sb ya yb primitive
    (fun z hz => transfer _ _ (roots z hz))

/-- Affordable graph specialization through the integer immediately before
the wide-seed terminal witness takes over. -/
theorem graph_price {top : ℕ} {u : P1.Words} {del : Finset I} {Γ : Finset K}
    (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ) (T : Finset K) (sub : T⊆Γ)
    (lo : 2295≤M.overhead) (hi : M.overhead≤2328) (G : Jet)
    (slope : G.natDegree=1) (quadratic : jetDegree G≤2) (seed : seedDegree G≤147)
    (roots : ∀ z∈T, jetAt G (M.label z) (F.scalar z)=0) : T.card≤1264360000000090 := by
  obtain ⟨A,B,sa,sb,ya,yb,prim,transfer⟩ := ClearedContact.representation G slope 2 147 quadratic seed
  exact price_law true M F T sub lo hi A B sa sb ya yb prim (fun z hz=>transfer _ _ (roots z hz))

#print axioms price
#print axioms graph_price

end
end Checkpoint.LightPacketQuadratic

namespace Checkpoint.LightPacket

open K1 (K I)
open K1_14 (Jet jetAt)
open K1_14_1 (CRTLift PoleData evaluated MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Research6966
open Finset Polynomial
open scoped Classical
open LightPacketGeometry
open Lower6960.PrefixRows (Common)

/-- The actual selected light-quadratic packet, with the quadratic roots paid. -/
theorem packet {u : P1.Words} {deleted : Finset I} {M : Model u deleted}
    {Γ : Finset K} (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (known : Common
      (evaluated crt (word M) LightRows.outer (LightRows.top M.overhead.toNat-1)) G)
    (quadratic : jetDegree G = 2) (linear : G.natDegree = 1)
    (seed : seedDegree G ≤ 80) (physical : HelperPhysicalModel.Model crt G) :
    Nonempty (Packet F crt) := by
  apply packet_of_quadratic_count F crt lo hi noPole residues known quadratic linear physical
  apply LightPacketQuadratic.price M F _ (filter_subset _ _) (by omega) (by omega) G linear quadratic.le seed
  intro z hz
  exact (mem_filter.mp hz).2

#print axioms packet

end Checkpoint.LightPacket

end Merged_CP_LightPacketQuadratic

-- merge9 module CP_CubicContactWindows
section Merged_CP_CubicContactWindows

set_option autoImplicit false
set_option Elab.async false

namespace Research6977.TraceLineArithmetic
open Finset K1
open scoped BigOperators
/-- Number of independent conditions allowed in one homogeneous jet layer
of total degree q at a root of multiplicity k. -/
def layer (l k r q:ℕ):ℕ:=
  ∑ i∈range (min q l+1),(k*r+min q l-(k*q+2*i))


end Research6977.TraceLineArithmetic

namespace Research6977.MixedCubicFibre
open Finset K1
open scoped BigOperators

def count (B l u:ℕ):ℕ:=(∑ j∈range (l+1),(B+1-j))*(u+1)

end Research6977.MixedCubicFibre

namespace Research6977.MixedCubicRationalSite
open Finset K1
open scoped BigOperators
open TraceLineArithmetic
abbrev invoice (u k r J l U:ℕ):ℕ:=∑ q∈range (J+1),(U+u*(J+l-q)+1)*TraceLineArithmetic.layer l k r q
end Research6977.MixedCubicRationalSite

namespace Research6977.MixedCubicMarkedRow
open Finset K1
open scoped BigOperators
open MixedCubicRationalSite (invoice)
/-- Each block is charged by its total degree even if its roots repeat. -/
def poleRate (u r J l U : ℕ) := max (2*invoice u 1 r J l U) (invoice u 2 r J l U)

structure Schedule where
  J : ℕ
  l : ℕ
  U : ℕ
  hit : ℕ
  extra : ℕ
  alternate : ℕ
  pole : ℕ
  positiveSlope : 0<l
  slopeFit : l≤J
  ordinaryFit : 3≤J-(hit-l)
  alternatePos : 0<alternate
  dropFit : (hit+extra-l-alternate+1)≤J
  deepFit : l≤J-(hit+extra-l-alternate+1)
  dropGain : (hit+extra-l-alternate+1)+alternate≤hit+extra-l+1
  polePos : 0<pole

def Schedule.drop (r : Schedule) := r.hit+r.extra-r.l-r.alternate+1
def Schedule.ordinaryFee (r : Schedule) (v : ℕ) :=
  invoice 0 1 r.hit r.J r.l r.U +
    (MixedCubicFibre.count (r.J-(r.hit-r.l)) r.l r.U -
      MixedCubicFibre.count (r.J-(r.hit-r.l)-3) (r.l-1) (r.U-v))
def Schedule.deepFee (r : Schedule) (v : ℕ) :=
  invoice 0 1 (r.hit+r.extra) r.J r.l r.U + invoice v 1 r.alternate (r.J-r.drop) r.l r.U

def Schedule.Room (r : Schedule) (h nodes deep v d W : ℕ) : Prop :=
  2*((nodes-deep)*r.ordinaryFee v + deep*r.deepFee v) +
    h*(poleRate 1 r.pole r.J r.l r.U + poleRate p r.pole r.J r.l r.U) <
    2*∑ q∈range (r.J+1),∑ b∈range (min q r.l+1),(r.U+1)*(W+b-d*q)


end Research6977.MixedCubicMarkedRow

namespace Research6977.MixedCubicStripSum
open Finset K1
open scoped BigOperators
open MixedCubicMarkedRow (Schedule)
/-- The interpolation height must fit the root count of each possible
stripping exponent. The two positive-exponent tests spend the two native
height credits, with the possibly negative credit kept on both sides. -/
def Fits (r : Schedule) (n a deep d P W : ℕ) : Prop :=
  r.alternate + r.l ≤ r.hit + r.extra ∧
  ∀ x ≤ min a deep, deep-x ≤ n-a →
    let y := deep-x
    let base := r.hit*a + r.pole*P + r.extra*x
    W+20*r.alternate ≤ base+(n-a)+(r.alternate-1)*y ∧
    ∀ j ≤ r.l, 0<j →
      W+20*r.alternate+j*(2*a+3*P) ≤ base+j*(3*d-1+y)+(r.alternate-2*j)*y ∨
      W+20*r.alternate+j*(a+4*P+x) ≤ base+j*(2*d-1+y)+(r.alternate-2*j)*y


end Research6977.MixedCubicStripSum

namespace Research6977.MixedCubicWordCount
open Finset K1
open scoped BigOperators
open MixedCubicMarkedRow (Schedule)
open MixedCubicStripSum (Fits)
def tariff (r : Schedule) (v : ℕ) : ℕ :=
  let e := r.J+2*r.l
  (Checkpoint.DirectionalPrice.rate e+(2*e-1))*(r.U+r.l*v)+(e-1)*e

/-- A schedule for each possible pair of shortening and deep-site counts. -/
def Windows (h v budget : ℕ) : Prop :=
  ∀ c < 54000, ∀ deep ≤ 262144-c,
    ∃ (r : Schedule) (W : ℕ), v≤r.U ∧ 0<W ∧ 3≤r.J+2*r.l ∧ r.J+2*r.l<64 ∧
      r.Room h (262144-c) deep v (131071+h-c) W ∧
      Fits r (262144-c) (179720-c) deep (131071+h-c) (2*h) W ∧
      tariff r v + 1 + (c+2)*v + deep*v/21 ≤ budget


end Research6977.MixedCubicWordCount

end Merged_CP_CubicContactWindows
