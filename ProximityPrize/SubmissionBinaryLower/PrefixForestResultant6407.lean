import ProximityPrize.SubmissionBinaryLower.PrefixCRTCoordinates6407
import ProximityPrize.SubmissionBinaryLower.PrefixMonicExtension6407
set_option Elab.async false

-- merged module PrefixCoordinateBasis6407
section Merged_PrefixCoordinateBasis6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A determinant certificate phrased in coordinates, to compose independent
CRT blocks and the weighted Taylor-coordinate change. -/
structure CoordinateBasis (π : R) {d : ℕ} (P : (Fin d→R)→Prop) (total : ℕ) where
  M : Matrix (Fin d) (Fin d) R
  image : ∀ v,P v ↔ ∃ u,M.mulVec u=v
  unit : R
  isUnit_unit : IsUnit unit
  determinant : M.det=π^total*unit

noncomputable def CoordinateBasis.transport {π : R} {d total : ℕ}
    {P Q : (Fin d→R)→Prop} (old : CoordinateBasis π P total)
    (A : Matrix (Fin d) (Fin d) R) (a : ℕ) (u : R) (uu : IsUnit u)
    (ad : A.det=π^a*u)
    (e : ∀ v,Q v ↔ ∃ k,P k ∧ A.mulVec k=v) :
    CoordinateBasis π Q (a+total) where
  M := A*old.M
  image v := by
    rw [e]
    constructor
    · rintro ⟨k,hk,rfl⟩
      obtain ⟨z,rfl⟩ := (old.image k).mp hk
      exact ⟨z,Matrix.mulVec_mulVec _ _ _ |>.symm⟩
    · rintro ⟨z,rfl⟩
      exact ⟨old.M.mulVec z,(old.image _).mpr ⟨z,rfl⟩,Matrix.mulVec_mulVec _ _ _⟩
  unit := u*old.unit
  isUnit_unit := uu.mul old.isUnit_unit
  determinant := by
    rw [Matrix.det_mul,ad,old.determinant,pow_add]
    ring

noncomputable def CoordinateBasis.root {π y : R} (pn : π≠0) {m total : ℕ} (pos : 0<m)
    (C₀ : R[X]→Prop) (b : CoordinateBasis π (fun v : Fin m→R => C₀ (vecPoly v)) total) :
    CoordinateBasis π
      (fun v : Fin m→R => ∃ q : R[X],(vecPoly v).comp
        (C y+C π*Polynomial.X)=C (π^m)*q ∧ C₀ q) (triangle m+total) := by
  apply b.transport (oneRootBasis π y m m) (triangle m) 1 isUnit_one
  · rw [oneRootBasis_det _ _ _ _ le_rfl,mul_one]
  · intro v
    rw [oneRootBasis_transfer π y pn m C₀ _ (vecPoly_lt v pos)]
    constructor
    · rintro ⟨k,eq,cond⟩
      refine ⟨k,cond,?_⟩
      funext i
      exact (vecPoly_coeff _ i).symm.trans
        ((congrArg (fun p : R[X] => p.coeff i.val) eq.symm).trans (vecPoly_coeff _ i))
    · rintro ⟨k,cond,rfl⟩
      exact ⟨k,rfl,cond⟩

private theorem sigmaBlock_det {n : ℕ} {d : Fin n→ℕ}
    (M : ∀ i,Matrix (Fin (d i)) (Fin (d i)) R) :
    (Matrix.blockDiagonal' M).det=∏ i,(M i).det := by
  classical
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  let e : {j : (i : Fin n) × Fin (d i) // j.1=i} ≃ Fin (d i) :=
    { toFun := fun j => j.2 ▸ j.1.2
      invFun := fun j => ⟨⟨i,j⟩,rfl⟩
      left_inv := by rintro ⟨⟨k,j⟩,rfl⟩; rfl
      right_inv := fun _ => rfl }
  rw [←Matrix.det_reindex_self e]
  congr 1
  ext a b
  exact Matrix.blockDiagonal'_apply_eq M i a b

private theorem sigmaBlock_vec {n : ℕ} {d : Fin n→ℕ}
    (M : ∀ i,Matrix (Fin (d i)) (Fin (d i)) R)
    (v : ((i : Fin n) × Fin (d i))→R) (i : Fin n) (j : Fin (d i)) :
    (Matrix.blockDiagonal' M).mulVec v ⟨i,j⟩=(M i).mulVec (fun k => v ⟨i,k⟩) j := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ ne
    apply Finset.sum_eq_zero
    intro l _
    change Matrix.blockDiagonal' M ⟨i,j⟩ ⟨k,l⟩ * v ⟨k,l⟩=0
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm ne),zero_mul]
  · simp

noncomputable def CoordinateBasis.blocks {π : R} {n : ℕ} {d : Fin n→ℕ}
    {P : ∀ i, (Fin (d i)→R)→Prop} {num : Fin n→ℕ}
    (b : ∀ i,CoordinateBasis π (P i) (num i)) :
    CoordinateBasis π (fun v => ∀ i,P i (fun j => v (finSigmaFinEquiv ⟨i,j⟩)))
      (∑ i,num i) := by
  classical
  let M := (Matrix.blockDiagonal' fun i => (b i).M).reindex finSigmaFinEquiv finSigmaFinEquiv
  have each (v : Fin (∑ i,d i)→R) (i : Fin n) (j : Fin (d i)) :
      M.mulVec v (finSigmaFinEquiv ⟨i,j⟩) =
        (b i).M.mulVec (fun k => v (finSigmaFinEquiv ⟨i,k⟩)) j := by
    unfold Matrix.mulVec dotProduct
    rw [← (Fintype.sum_equiv (finSigmaFinEquiv (n := d)) _ _ (fun _ => rfl))]
    have eq (k : (i : Fin n) × Fin (d i)) :
        M (finSigmaFinEquiv ⟨i,j⟩) (finSigmaFinEquiv k) =
          (Matrix.blockDiagonal' fun i => (b i).M) ⟨i,j⟩ k := by
      unfold M
      change (Matrix.blockDiagonal' fun i => (b i).M)
        ((finSigmaFinEquiv (n := d)).symm (finSigmaFinEquiv ⟨i,j⟩))
        ((finSigmaFinEquiv (n := d)).symm (finSigmaFinEquiv k))=_
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    simp only [eq]
    exact sigmaBlock_vec (fun i => (b i).M) (fun k => v (finSigmaFinEquiv k)) i j
  refine ⟨M,?_,∏ i,(b i).unit,?_,?_⟩
  · intro v
    constructor
    · intro h
      choose coords hc using fun i => ((b i).image _).mp (h i)
      refine ⟨fun k => coords (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2,?_⟩
      funext k
      obtain ⟨⟨i,j⟩,rfl⟩ := (finSigmaFinEquiv (n := d)).surjective k
      rw [each]
      have eq : (fun k : Fin (d i) =>
          coords (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i,k⟩)).1
            (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i,k⟩)).2) = coords i := by
        funext l
        have e := (finSigmaFinEquiv (n := d)).symm_apply_apply ⟨i,l⟩
        exact congrArg (fun t : (k : Fin n) × Fin (d k) => coords t.1 t.2) e
      rw [eq]
      exact congrFun (hc i) j
    · rintro ⟨u,rfl⟩ i
      apply ((b i).image _).mpr
      refine ⟨fun j => u (finSigmaFinEquiv ⟨i,j⟩),?_⟩
      funext j
      exact (each u i j).symm
  · exact IsUnit.prod_univ_iff.mpr fun i => (b i).isUnit_unit
  · rw [Matrix.det_reindex_self,sigmaBlock_det]
    simp only [CoordinateBasis.determinant,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

noncomputable def CoordinateBasis.crt {π : R} {n : ℕ}
    (T : Fin n→R[X]) (mon : ∀ i,(T i).Monic) (cop : Pairwise fun i j => IsCoprime (T i) (T j))
    (pos : ∀ i,0<(T i).natDegree) (np : 0<n)
    (P : Fin n→R[X]→Prop) (num : Fin n→ℕ)
    (b : ∀ i,CoordinateBasis π (fun v : Fin (T i).natDegree→R => P i (vecPoly v)) (num i)) :
    CoordinateBasis π (fun v : Fin (∑ i,(T i).natDegree)→R =>
      ∀ i,P i (vecPoly v %ₘ T i)) (∑ i,num i) := by
  let e := LinearEquiv.ofBijective (crtCoordinates T) (crtCoordinates_bijective T mon cop pos np)
  let A := e.symm.toLinearMap.toMatrix'
  have lu : IsUnit A.det := by
    apply Matrix.isUnit_det_of_left_inverse (B := e.toLinearMap.toMatrix')
    have eq : e.toLinearMap.comp e.symm.toLinearMap=LinearMap.id := by
      apply LinearMap.ext
      exact e.apply_symm_apply
    rw [←LinearMap.toMatrix'_comp,eq,LinearMap.toMatrix'_id]
  have mv (v) : A.mulVec v=e.symm v := by
    rw [←Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
    rfl
  have inv (v) : (∀ i,P i (vecPoly v %ₘ T i)) ↔
      ∀ i,P i (vecPoly (fun j => (e v) (finSigmaFinEquiv ⟨i,j⟩))) := by
    apply forall_congr'
    intro i
    have eq : (fun j => (e v) (finSigmaFinEquiv ⟨i,j⟩))=
        (fun j : Fin (T i).natDegree => ((vecPoly v) %ₘ T i).coeff j.val) := by
      funext j
      exact crtCoordinates_apply T v i j
    rw [eq,vecPoly_recover]
    exact natDegree_modByMonic_lt _ (mon i) (fun h => by have p := pos i; simp [h] at p)
  have h := (CoordinateBasis.blocks b).transport A 0 A.det lu (by simp) (Q := fun v =>
    ∀ i,P i (vecPoly v %ₘ T i)) (fun v => by
      rw [inv]
      constructor
      · intro each
        exact ⟨e v,each,(mv _).trans (e.symm_apply_apply v)⟩
      · rintro ⟨k,each,h⟩
        rw [mv] at h
        rwa [←h,e.apply_symm_apply])
  simpa only [zero_add] using h

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixCoordinateBasis6407

-- merged module PrefixExtensionBasis6407
section Merged_PrefixExtensionBasis6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem monicExtension_coeff (T : R[X]) (d e : ℕ)
    (u : Fin d→R) (v : Fin e→R) (i : Fin (d+e)) :
    ((monicExtensionMatrix T d e).mulVec (fun j => j.addCases u v)) i
      = (vecPoly u+T*vecPoly v).coeff i.val := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,monicExtensionMatrix,Matrix.of_apply,
    Fin.val_castAdd,Fin.val_natAdd]
  rw [coeff_add]
  unfold vecPoly
  rw [Finset.mul_sum,finsetSum_coeff,finsetSum_coeff]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [if_pos j.isLt]
    simp only [coeff_monomial,Finsupp.single_apply]
    split_ifs <;> simp_all
  · apply Finset.sum_congr rfl
    intro j _
    rw [if_neg (by omega : ¬ d+j.val<d),Nat.add_sub_cancel_left]
    rw [←C_mul_X_pow_eq_monomial]
    have eq : T*(C (v j)*Polynomial.X^j.val)=C (v j)*(T*Polynomial.X^j.val) := by ring
    rw [eq,coeff_C_mul,mul_comm]

private theorem monicExtension_vec (T : R[X]) (d e : ℕ)
    (mon : T.Monic) (deg : T.natDegree=d) (pos : 0<d)
    (u : Fin d→R) (v : Fin e→R) :
    vecPoly ((monicExtensionMatrix T d e).mulVec (fun j => j.addCases u v))=
      vecPoly u+T*vecPoly v := by
  have bound : (vecPoly u+T*vecPoly v).natDegree<d+e := by
    by_cases ep : 0<e
    · apply (natDegree_add_le _ _).trans_lt
      refine max_lt (by have q := vecPoly_lt u pos; omega) ?_
      have p := vecPoly_lt v ep
      exact (natDegree_mul_le (p := T) (q := vecPoly v)).trans_lt (by omega)
    · have e0 : e=0 := by omega
      subst e
      have z : v=0 := Subsingleton.elim _ _
      rw [z,vecPoly_zero,mul_zero,add_zero,Nat.add_zero]
      exact vecPoly_lt u pos
  rw [←vecPoly_recover _ bound]
  congr 1
  funext i
  exact monicExtension_coeff T d e u v i

noncomputable def CoordinateBasis.extend {π : R} {d total : ℕ}
    (T : R[X]) (mono : T.Monic) (deg : T.natDegree=d) (pos : 0<d) (e : ℕ)
    (P : R[X]→Prop) (b : CoordinateBasis π (fun v : Fin d→R => P (vecPoly v)) total)
    (stable : ∀ p q : R[X],P (p+T*q)↔P p) :
    CoordinateBasis π (fun v : Fin (d+e)→R => P (vecPoly v)) total := by
  classical
  let B := (Matrix.fromBlocks b.M (0:Matrix (Fin d) (Fin e) R) (0:Matrix (Fin e) (Fin d) R) (1:Matrix (Fin e) (Fin e) R)).reindex
    finSumFinEquiv finSumFinEquiv
  have detB : B.det=π^total*b.unit := by
    unfold B
    rw [Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,b.determinant]
  have bi (z : Fin (d+e)→R) (u : Fin d→R) (v : Fin e→R)
      (zz : z=fun j => j.addCases u v) (i : Fin (d+e)) :
      B.mulVec z i=i.addCases (b.M.mulVec u) v := by
    rw [zz]
    induction i using Fin.addCases with
    | left k =>
      simp only [Fin.addCases_left,Matrix.mulVec,dotProduct]
      rw [Fin.sum_univ_add]
      simp [B,Matrix.reindex_apply,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂]
    | right k =>
      simp only [Fin.addCases_right,Matrix.mulVec,dotProduct]
      rw [Fin.sum_univ_add]
      simp [B,Matrix.reindex_apply,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.one_apply]
  let E := monicExtensionMatrix T d e
  refine ⟨E*B,?_,b.unit,b.isUnit_unit,?_⟩
  · intro z
    constructor
    · intro pz
      obtain ⟨r,h,rd,hd,decomp⟩ := monicExtension_decompose T (vecPoly z) mono d e deg
        (vecPoly_lt z (by omega)) pos
      have pr : P r := (stable r h).mp (decomp ▸ pz)
      let rc (i : Fin d) := r.coeff i.val
      let hc (i : Fin e) := h.coeff i.val
      have rcEq : vecPoly rc=r := vecPoly_recover r rd
      have hcEq : vecPoly hc=h := by
        rcases hd with eh | hd
        · subst h
          have e : hc=0 := by funext i; simp [hc]
          rw [e,vecPoly_zero]
        · exact vecPoly_recover h hd
      obtain ⟨u,ue⟩ := (b.image rc).mp (rcEq ▸ pr)
      refine ⟨fun j => j.addCases u hc,?_⟩
      rw [←Matrix.mulVec_mulVec]
      have eq : B.mulVec (fun j => j.addCases u hc)=(fun j => j.addCases rc hc) := by
        funext j
        rw [bi _ u hc rfl,ue]
      rw [eq]
      have pe : vecPoly (E.mulVec (fun j => j.addCases rc hc))=vecPoly z := by
        rw [monicExtension_vec T d e mono deg pos,rcEq,hcEq,←decomp]
      funext i
      exact (vecPoly_coeff _ i).symm.trans
        ((congrArg (fun p : R[X] => p.coeff i.val) pe).trans (vecPoly_coeff _ i))
    · rintro ⟨x,rfl⟩
      let u : Fin d→R := fun i => x (Fin.castAdd e i)
      let v : Fin e→R := fun i => x (Fin.natAdd d i)
      have xx : x=fun j => j.addCases u v := by
        funext j
        induction j using Fin.addCases <;> simp [u,v]
      rw [←Matrix.mulVec_mulVec]
      have bx : B.mulVec x=fun j => j.addCases (b.M.mulVec u) v := by
        funext j
        exact bi x u v xx j
      rw [bx,monicExtension_vec T d e mono deg pos,stable]
      exact (b.image _).mpr ⟨u,rfl⟩
  · rw [Matrix.det_mul,monicExtensionMatrix_det T mono d e deg,one_mul,detB]

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixExtensionBasis6407

-- merged module PrefixForestBasis6407
section Merged_PrefixForestBasis6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

def JetTree.cost : {h : ℕ}→JetTree R h→ℕ
  | 0,node => triangle node.2
  | _+1,node => triangle node.2.1+(node.2.2.map JetTree.cost).sum

def JetTree.admissible (red : R→+*k) : {h : ℕ}→JetTree R h→Prop
  | 0,node => 0<node.2
  | _+1,node =>
    0<node.2.1 ∧ (node.2.2.map JetTree.mass).sum≤node.2.1 ∧
      node.2.2.Pairwise (fun a b => red a.center≠red b.center) ∧
      ∀ child∈node.2.2,JetTree.admissible red child

theorem JetTree.admissible_mass (red : R→+*k) {h : ℕ} {T : JetTree R h}
    (good : T.admissible red) : 0<T.mass := by
  cases h with
  | zero => exact good
  | succ _ => exact good.1

theorem JetTree.admissible_consistent (red : R→+*k) {h : ℕ} {T : JetTree R h}
    (good : T.admissible red) : T.consistent := by
  induction h with
  | zero => trivial
  | succ h ih =>
    exact ⟨good.2.1,fun c hc => ih (good.2.2.2 c hc)⟩

noncomputable def CoordinateBasis.free (π : R) (d : ℕ) :
    CoordinateBasis π (fun _ : Fin d→R => True) 0 where
  M := 1
  image _ := by simp
  unit := 1
  isUnit_unit := isUnit_one
  determinant := by simp

private theorem JetTree.add_mul_iff (π : R) {h : ℕ} (node : JetTree R h)
    {T p q : R[X]} (ht : node.satisfies π T) :
    node.satisfies π (p+T*q)↔node.satisfies π p := by
  constructor
  · intro h
    have e := JetTree.add π node _ _ h (JetTree.mul_right π node _ (-q) ht)
    simpa only [mul_neg,add_neg_cancel_right] using e
  · intro h
    exact JetTree.add π node _ _ h (JetTree.mul_right π node _ _ ht)

private noncomputable def CoordinateBasis.resize {π : R} {d e idx : ℕ}
    (P : R[X]→Prop) (eq : d=e)
    (b : CoordinateBasis π (fun v : Fin d→R => P (vecPoly v)) idx) :
    CoordinateBasis π (fun v : Fin e→R => P (vecPoly v)) idx := by
  subst e
  exact b

private noncomputable def forest_of_basis (π : R) (red : R→+*k) (redπ : red π=0)
    (units : ∀ x,red x≠0→IsUnit x) {h n : ℕ} (F : Fin n→JetTree R h)
    (good : ∀ i,(F i).admissible red)
    (distinct : Pairwise fun i j => red (F i).center≠red (F j).center)
    (D : ℕ) (le : (∑ i,(F i).mass)≤D)
    (b : ∀ i,CoordinateBasis π (fun v : Fin (F i).mass→R =>
      (F i).satisfies π (vecPoly v)) (F i).cost) :
    CoordinateBasis π (fun v : Fin D→R => ∀ i,(F i).satisfies π (vecPoly v))
      (∑ i,(F i).cost) := by
  classical
  by_cases nz : 0<n
  · choose roots len satisfies chart using fun i =>
      (F i).monic_annihilator_chart π ((F i).admissible_consistent red (good i))
    let T (i : Fin n) := linearProduct (roots i)
    have mon (i : Fin n) : (T i).Monic := linearProduct_monic _
    have deg (i : Fin n) : (T i).natDegree=(F i).mass :=
      (linearProduct_degree _).trans (len i)
    have pos (i : Fin n) : 0<(T i).natDegree := by
      rw [deg]
      exact (F i).admissible_mass red (good i)
    have lifts (i : Fin n) (x : R) (hx : x∈roots i) : red x=red (F i).center := by
      apply sub_eq_zero.mp
      rw [←map_sub]
      obtain ⟨z,e⟩ := chart i x hx
      rw [e,map_mul,redπ,zero_mul]
    have cop (i j : Fin n) (ne : i≠j) : IsCoprime (T i) (T j) := by
      apply linearProduct_coprime
      intro a ha b hb
      apply units
      rw [map_sub,lifts i a ha,lifts j b hb]
      exact sub_ne_zero.mpr (distinct ne)
    have bb (i : Fin n) : CoordinateBasis π (fun v : Fin (T i).natDegree→R =>
        (F i).satisfies π (vecPoly v)) (F i).cost := by
      exact CoordinateBasis.resize ((F i).satisfies π) (deg i).symm (b i)
    let M := ∑ i,(T i).natDegree
    have bd : M≤D := by simp [M,deg,le]
    have MP : 0<M := (pos ⟨0,nz⟩).trans_le
      (Finset.single_le_sum (fun i _ => Nat.zero_le ((T i).natDegree)) (Finset.mem_univ (⟨0,nz⟩ : Fin n)))
    have col (v : Fin M→R) :
        (∀ i,(F i).satisfies π (vecPoly v %ₘ T i)) ↔
          ∀ i,(F i).satisfies π (vecPoly v) :=
      forall_congr' fun i => (F i).remainder_iff π (T i) _ (satisfies i)
    let c := CoordinateBasis.crt T mon (fun _ _ ne => cop _ _ ne) pos nz
      (fun i => (F i).satisfies π) (fun i => (F i).cost) bb
    let cc : CoordinateBasis π (fun v : Fin M→R => ∀ i,(F i).satisfies π (vecPoly v))
        (∑ i,(F i).cost) :=
      ⟨c.M,fun v => (col v).symm.trans (c.image v),c.unit,c.isUnit_unit,c.determinant⟩
    let P : R[X] := ∏ i,T i
    have Pmon : P.Monic := monic_prod_of_monic _ _ fun i _ => mon i
    have Pdeg : P.natDegree=M := natDegree_prod Finset.univ T fun i _ => (mon i).ne_zero
    have stable (p q : R[X]) :
        (∀ i,(F i).satisfies π (p+P*q)) ↔ ∀ i,(F i).satisfies π p := by
      apply forall_congr'
      intro i
      obtain ⟨z,e⟩ := (Finset.dvd_prod_of_mem T (Finset.mem_univ i) : T i∣P)
      have hp : (F i).satisfies π P := by
        unfold P
        rw [e]
        exact JetTree.mul_right π (F i) _ z (satisfies i)
      exact JetTree.add_mul_iff π (F i) hp
    have out := CoordinateBasis.extend P Pmon Pdeg MP (D-M) (fun p =>
      ∀ i,(F i).satisfies π p) cc stable
    exact CoordinateBasis.resize (fun p => ∀ i,(F i).satisfies π p) (Nat.add_sub_of_le bd) out
  · have eq : n=0 := by omega
    subst n
    simpa using CoordinateBasis.free π D

noncomputable def forestBasis (π : R) (pn : π≠0) (red : R→+*k) (redπ : red π=0)
    (units : ∀ x,red x≠0→IsUnit x) {h n : ℕ} (F : Fin n→JetTree R h)
    (good : ∀ i,(F i).admissible red)
    (distinct : Pairwise fun i j => red (F i).center≠red (F j).center)
    (D : ℕ) (le : (∑ i,(F i).mass)≤D) :
    CoordinateBasis π (fun v : Fin D→R => ∀ i,(F i).satisfies π (vecPoly v))
      (∑ i,(F i).cost) := by
  induction h generalizing n D with
  | zero =>
    apply forest_of_basis π red redπ units F good distinct D le
    intro i
    let node := F i
    change R × ℕ at node
    let m := node.2
    let y := node.1
    have pos : 0<m := good i
    let b := CoordinateBasis.root (y := y) pn pos (fun _ => True) (CoordinateBasis.free π m)
    have e (v : Fin m→R) :
        JetTree.satisfies π (h := 0) node (vecPoly v) ↔ ∃ q : R[X],(vecPoly v).comp
          (C y+C π*Polynomial.X)=C (π^m)*q ∧ True := by
      change ClusterCondition π y 1 m (vecPoly v) ↔ _
      simp [ClusterCondition,dvd_def]
    exact ⟨b.M,fun v => (e v).trans (b.image v),b.unit,b.isUnit_unit,
      by change b.M.det=π^triangle m*b.unit; simpa only [add_zero] using b.determinant⟩
  | succ h ih =>
    apply forest_of_basis π red redπ units F good distinct D le
    intro i
    let node := F i
    change R × ℕ × List (JetTree R h) at node
    let m := node.2.1
    let y := node.1
    let kids := node.2.2
    let G (j : Fin kids.length) := kids.get j
    have hi : JetTree.admissible red (h := h+1) node := good i
    have pos : 0<m := hi.1
    have inKids (j : Fin kids.length) : G j∈kids := List.get_mem _ _
    have kg (j : Fin kids.length) : (G j).admissible red := hi.2.2.2 _ (inKids j)
    have kpair : kids.Pairwise (fun a b => red a.center≠red b.center) := hi.2.2.1
    have kdis : Pairwise fun j l => red (G j).center≠red (G l).center := by
      intro j l ne
      rcases lt_or_gt_of_ne ne with jlt | llt
      · exact List.pairwise_iff_get.mp kpair _ _ jlt
      · exact Ne.symm (List.pairwise_iff_get.mp kpair _ _ llt)
    have sum_eq {f : JetTree R h→ℕ} : (∑ j,f (G j))=(kids.map f).sum := by
      rw [←List.sum_ofFn]
      congr 1
      apply List.ext_getElem <;> simp [G]
    have cap : (∑ j,(G j).mass)≤m := by rw [sum_eq]; exact hi.2.1
    let childBasis := ih G kg kdis m cap
    let b := CoordinateBasis.root (y := y) pn pos
      (fun q => ∀ j,(G j).satisfies π q) childBasis
    have e (v : Fin m→R) :
        JetTree.satisfies π (h := h+1) node (vecPoly v) ↔ ∃ q : R[X],(vecPoly v).comp
          (C y+C π*Polynomial.X)=C (π^m)*q ∧ ∀ j,(G j).satisfies π q := by
      change (∃ q : R[X],(vecPoly v).comp (C y+C π*Polynomial.X)=C (π^m)*q ∧
        ∀ c∈kids,c.satisfies π q) ↔ _
      constructor
      · rintro ⟨q,eq,all⟩
        exact ⟨q,eq,fun j => all _ (inKids j)⟩
      · rintro ⟨q,eq,all⟩
        refine ⟨q,eq,?_⟩
        intro c hc
        obtain ⟨j,hj⟩ := List.mem_iff_get.mp hc
        exact hj ▸ all j
    refine ⟨b.M,fun v => (e v).trans (b.image v),b.unit,b.isUnit_unit,?_⟩
    change b.M.det=π^(triangle m+(kids.map JetTree.cost).sum)*b.unit
    rw [←sum_eq]
    exact b.determinant

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixForestBasis6407

-- merged module PrefixForestResultant6407
section Merged_PrefixForestResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

def JetTree.squareMass : {h : ℕ}→JetTree R h→ℕ
  | 0,t => t.2^2
  | _+1,t => t.2.1^2+(t.2.2.map JetTree.squareMass).sum

def JetTree.double : {h : ℕ}→JetTree R h→JetTree R h
  | 0,t => (t.1,2*t.2)
  | _+1,t => (t.1,2*t.2.1,t.2.2.map JetTree.double)

@[simp] theorem JetTree.double_center {h : ℕ} (t : JetTree R h) :
    t.double.center=t.center := by cases h <;> rfl

@[simp] theorem JetTree.double_mass {h : ℕ} (t : JetTree R h) :
    t.double.mass=2*t.mass := by cases h <;> rfl

private theorem triangle_double (m : ℕ) : triangle (2*m)=2*triangle m+m^2 := by
  have a := two_triangle m
  have b := two_triangle (2*m)
  nlinarith

theorem JetTree.double_cost {h : ℕ} (t : JetTree R h) :
    t.double.cost=2*t.cost+t.squareMass := by
  induction h with
  | zero =>
    change triangle (2*t.2)=2*triangle t.2+t.2^2
    exact triangle_double _
  | succ h ih =>
    change triangle (2*t.2.1)+((t.2.2.map JetTree.double).map JetTree.cost).sum =
      2*(triangle t.2.1+(t.2.2.map JetTree.cost).sum)+
        (t.2.1^2+(t.2.2.map JetTree.squareMass).sum)
    rw [triangle_double,List.map_map]
    generalize t.2.2=k
    induction k with
    | nil => simp
    | cons s k step =>
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,ih]
      omega

theorem JetTree.double_admissible (red : R→+*k) {h : ℕ} (t : JetTree R h)
    (ad : t.admissible red) : t.double.admissible red := by
  induction h with
  | zero =>
    change 0<t.2 at ad
    change 0<2*t.2
    omega
  | succ h ih =>
    change 0<t.2.1 ∧ _ at ad
    change 0<2*t.2.1 ∧ ((t.2.2.map JetTree.double).map JetTree.mass).sum≤2*t.2.1 ∧
      (t.2.2.map JetTree.double).Pairwise (fun a b => red a.center≠red b.center) ∧
      ∀ c∈t.2.2.map JetTree.double,c.admissible red
    refine ⟨by omega,?_,?_,?_⟩
    · rw [List.map_map]
      have sq (l : List (JetTree R h)) :
          (l.map (JetTree.mass ∘ JetTree.double)).sum=2*(l.map JetTree.mass).sum := by
        induction l with
        | nil => simp
        | cons a l ih => simp [ih,Nat.mul_add]
      rw [sq]
      exact Nat.mul_le_mul_left 2 ad.2.1
    · rw [List.pairwise_map]
      simpa only [JetTree.double_center] using ad.2.2.1
    · intro c hc
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
      exact ih s (ad.2.2.2 _ hs)

theorem JetTree.satisfies_zero (π : R) {h : ℕ} (t : JetTree R h) :
    t.satisfies π 0 := by
  induction h with
  | zero => simp [JetTree.satisfies,ClusterCondition]
  | succ h ih =>
    exact ⟨0,by simp,fun c _ => ih c⟩

theorem JetTree.satisfies_double_product (π : R) {h : ℕ} (t : JetTree R h) (p q : R[X])
    (hp : t.satisfies π p) (hq : t.satisfies π q) : t.double.satisfies π (p*q) := by
  induction h generalizing p q with
  | zero =>
    change ClusterCondition π t.1 1 (2*t.2) (p*q)
    rw [two_mul]
    exact clusters_product _ _ _ _ _ hp hq
  | succ h ih =>
    obtain ⟨u,eu,hu⟩ := hp
    obtain ⟨v,ev,hv⟩ := hq
    refine ⟨u*v,?_,?_⟩
    · change (p*q).comp (C t.1+C π*Polynomial.X)=C (π^(2*t.2.1))*(u*v)
      rw [mul_comp,eu,ev,two_mul,pow_add,map_mul]
      ring
    · intro c hc
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
      exact ih s _ _ (hu s hs) (hv s hs)

noncomputable def CoordinateBasis.polynomial {π : R} {n idx : ℕ}
    (P : R[X]→Prop) (B : CoordinateBasis π (fun v : Fin n→R => P (vecPoly v)) idx) :
    PolynomialBasisCertificate π P n idx where
  matrix := B.M
  columns j := by
    apply (B.image _).mpr
    exact ⟨Pi.single j 1, by funext i; simp⟩
  spans p h hp := by
    have r := vecPoly_recover p h
    obtain ⟨v,eq⟩ := (B.image (fun i => p.coeff i.val)).mp (by rw [r]; exact hp)
    exact ⟨v,fun i => (congrFun eq i).symm⟩
  unit := B.unit
  unit_isUnit := B.isUnit_unit
  det_eq := B.determinant

/-- The resultant spends the sum of squared weights of every finite
admissible forest whose constraints are obeyed by both inputs. -/
theorem forest_resultant_budget (π : R) (pn : π≠0)
    (red : R→+*k) (redπ : red π=0) (units : ∀ x,red x≠0→IsUnit x)
    {h n : ℕ} (F : Fin n→JetTree R h)
    (ad : ∀ i,(F i).admissible red)
    (separated : Pairwise fun i j => red (F i).center≠red (F j).center)
    (f g : R[X]) (d e : ℕ) (dp : 0<d) (ep : 0<e)
    (fd : f.natDegree≤d) (gd : g.natDegree≤e)
    (fits_d : (∑ i,(F i).mass)≤d) (fits_e : (∑ i,(F i).mass)≤e)
    (hf : ∀ i,(F i).satisfies π f) (hg : ∀ i,(F i).satisfies π g) :
    π^(∑ i,(F i).squareMass)∣resultant f g d e := by
  let P (p : R[X]) := ∀ i,(F i).satisfies π p
  let Q (p : R[X]) := ∀ i,(F i).double.satisfies π p
  let b₁ := (forestBasis π pn red redπ units F ad separated d fits_d).polynomial P
  let b₂ := (forestBasis π pn red redπ units F ad separated e fits_e).polynomial P
  have a₂ (i : Fin n) : (F i).double.admissible red := JetTree.double_admissible red _ (ad i)
  have sep₂ : Pairwise fun i j => red (F i).double.center≠red (F j).double.center := by
    simpa only [JetTree.double_center] using separated
  have le₂ : (∑ i,(F i).double.mass)≤d+e := by
    simp only [JetTree.double_mass,←Finset.mul_sum]
    omega
  have sum₂ : (∑ i,(F i).double.cost)=2*(∑ i,(F i).cost)+(∑ i,(F i).squareMass) := by
    simp only [JetTree.double_cost,Finset.sum_add_distrib,Finset.mul_sum]
  have b₃ := (forestBasis π pn red redπ units (fun i => (F i).double)
    a₂ sep₂ (d+e) le₂).polynomial Q
  apply budget_from_polynomial_bases π pn P Q (fun _ => JetTree.satisfies_zero _ _)
    (fun a b ha hb i => JetTree.satisfies_double_product _ _ a b (ha i) (hb i))
    (fun a b ha hb i => JetTree.add _ _ a b (ha i) (hb i)) f g d e dp ep fd gd hf hg _ _ b₁ b₂
  rwa [←sum₂]

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixForestResultant6407
