import ProximityPrize.SubmissionBinaryLower.PrefixLatticeBudget6407
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Taylor

-- Source unit PrefixCRT6407.lean
section UnitOfPrefixCRT6407
set_option Elab.async false

-- merged module PrefixOneRootBasis6407
section Merged_PrefixOneRootBasis6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {R : Type*} [CommRing R] [IsDomain R]

def ClusterCondition (π y : R) (s m : ℕ) (p : R[X]) : Prop :=
  C (π^m)∣p.comp (C y+C (π^s)*X)

theorem clusters_add (π y : R) (s m : ℕ) {p q : R[X]}
    (hp : ClusterCondition π y s m p) (hq : ClusterCondition π y s m q) :
    ClusterCondition π y s m (p+q) := by
  unfold ClusterCondition at *
  rw [add_comp]
  exact dvd_add hp hq

theorem clusters_product (π y : R) (s m n : ℕ) {p q : R[X]}
    (hp : ClusterCondition π y s m p) (hq : ClusterCondition π y s n q) :
    ClusterCondition π y s (m+n) (p*q) := by
  unfold ClusterCondition at *
  rw [mul_comp,pow_add,C_mul]
  exact mul_dvd_mul hp hq

/-- A single node imposes just a diagonal power condition in its Taylor basis. -/
theorem one_root_condition (π y : R) (pn : π≠0) (m : ℕ) (p : R[X]) :
    ClusterCondition π y 1 m p ↔ ∀ j,π^(m-j)∣(taylor y p).coeff j := by
  unfold ClusterCondition
  simp only [pow_one]
  have shift : p.comp (C y+C π*X)=(taylor y p).comp (C π*X) := by
    rw [taylor_apply,comp_assoc,add_comp,X_comp,C_comp,add_comm]
  rw [shift,C_dvd_iff_dvd_coeff]
  simp only [comp_C_mul_X_coeff]
  constructor
  · intro h j
    by_cases jle : j≤ m
    · have d := h j
      rw [show m=j+(m-j) by omega,pow_add,mul_comm ((taylor y p).coeff j)] at d
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ pn)).mp d
    · rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
      exact one_dvd _
  · intro h j
    by_cases jle : j≤ m
    · rw [show m=j+(m-j) by omega,pow_add,mul_comm ((taylor y p).coeff j)]
      exact mul_dvd_mul dvd_rfl (h j)
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : m≤ j)) _

noncomputable def oneRootBasis (π y : R) (m D : ℕ) : Matrix (Fin D) (Fin D) R :=
  Matrix.of fun i j => π^(m-j.val)*(((X-C y)^j.val).coeff i.val)

private theorem diagonal_sum (m D : ℕ) (mD : m≤ D) :
    (∑ j : Fin D,(m-j.val))=triangle m := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => m-j)]
  have cut : (∑ j∈Finset.range D,(m-j))=∑ j∈Finset.range m,(m-j) := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr mD)
    intro j _ not
    exact Nat.sub_eq_zero_of_le (by have : ¬j< m := fun h => not (Finset.mem_range.mpr h); omega)
  rw [cut]
  clear cut mD
  induction m with
  | zero => simp [triangle]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [tsub_zero,Nat.succ_eq_add_one,Nat.add_sub_add_right]
    rw [ih]
    have u := two_triangle m
    have v := two_triangle (m+1)
    nlinarith

theorem oneRootBasis_det (π y : R) (m D : ℕ) (mD : m≤ D) :
    (oneRootBasis π y m D).det=π^(triangle m) := by
  have upper : (oneRootBasis π y m D).IsUpperTriangular := by
    intro i j hi
    change j.val < i.val at hi
    unfold oneRootBasis
    rw [Matrix.of_apply]
    have deg : ((X-C y)^j.val : R[X]).natDegree≤ j.val := by
      rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hi),mul_zero]
  rw [Matrix.det_of_isUpperTriangular upper]
  have diag (i : Fin D) : oneRootBasis π y m D i i=π^(m-i.val) := by
    unfold oneRootBasis
    rw [Matrix.of_apply]
    have mono := (monic_X_sub_C y).pow i.val
    have deg : ((X-C y)^i.val : R[X]).natDegree=i.val := by
      rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    have lc := mono.leadingCoeff
    rw [←coeff_natDegree,deg] at lc
    rw [lc,mul_one]
  simp only [diag]
  have powers : (∏ i∈Finset.univ,π^(m-(i:Fin D).val))=
      π^(∑ i∈Finset.univ,(m-(i:Fin D).val)) := by
    have gen (s : Finset (Fin D)) : (∏ i∈s,π^(m-i.val))=π^(∑ i∈s,(m-i.val)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s h ih => rw [Finset.prod_insert h,Finset.sum_insert h,ih,pow_add]
    exact gen _
  rw [powers,diagonal_sum m D mD]

theorem oneRootBasis_span (π y : R) (pn : π≠0) (m D : ℕ)
    (p : R[X]) (degree : p.natDegree< D) (cap : ClusterCondition π y 1 m p) :
    ∃ v : Fin D→ R,∀ i : Fin D,p.coeff i.val=
      ∑ j : Fin D,oneRootBasis π y m D i j*v j := by
  have divis := (one_root_condition π y pn m p).mp cap
  choose v hv using fun j : Fin D => divis j.val
  have td : (taylor y p).natDegree< D := (natDegree_taylor _ _).trans_lt degree
  have e := (taylor y p).as_sum_range_C_mul_X_pow' td
  rw [←Fin.sum_univ_eq_sum_range (fun j : ℕ => C ((taylor y p).coeff j)*X^j)] at e
  have ex := congrArg (taylorAlgHom (-y)) e
  change taylor (-y) (taylor y p)=taylorAlgHom (-y)
    (∑ j : Fin D,C ((taylor y p).coeff j)*X^j.val) at ex
  rw [taylor_taylor,neg_add_cancel,taylor_zero,map_sum] at ex
  refine ⟨v,?_⟩
  intro i
  rw [ex,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  have yy : X+C (-y)=X-C y := by simp [sub_eq_add_neg]
  change (taylor (-y) (C ((taylor y p).coeff j.val)*X^j.val)).coeff i.val=
    oneRootBasis π y m D i j*v j
  rw [taylor_mul,taylor_C,taylor_X_pow,yy,coeff_C_mul,hv]
  simp only [oneRootBasis,Matrix.of_apply]
  ring

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixOneRootBasis6407

-- merged module PrefixTreeAnnihilator6407
section Merged_PrefixTreeAnnihilator6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Finite Taylor trees of bounded height. Residues are represented by
chosen lifts in the coefficient ring. -/
def JetTree (R : Type*) : ℕ→ Type _
  | 0 => R × ℕ
  | h+1 => R × ℕ × List (JetTree R h)

def JetTree.center : {h : ℕ}→ JetTree R h→ R
  | 0,node => node.1
  | _+1,node => node.1

def JetTree.mass : {h : ℕ}→ JetTree R h→ℕ
  | 0,node => node.2
  | _+1,node => node.2.1

def JetTree.consistent : {h : ℕ}→ JetTree R h→ Prop
  | 0,_ => True
  | _+1,node =>
      (node.2.2.map JetTree.mass).sum≤ node.2.1 ∧
        ∀ child∈node.2.2,JetTree.consistent child

noncomputable def JetTree.satisfies (π : R) : {h : ℕ}→ JetTree R h→ R[X]→ Prop
  | 0,node,p => ClusterCondition π node.1 1 node.2 p
  | _+1,node,p =>
      ∃ q : R[X],p.comp (C node.1+C π*X)=C (π^node.2.1)*q ∧
        ∀ child∈node.2.2,JetTree.satisfies π child q

theorem JetTree.mul_right (π : R) {h : ℕ} (node : JetTree R h) (p q : R[X])
    (hp : node.satisfies π p) : node.satisfies π (p*q) := by
  induction h generalizing p q with
  | zero =>
    change R × ℕ at node
    rcases node with ⟨y,m⟩
    change ClusterCondition π y 1 m (p*q)
    change ClusterCondition π y 1 m p at hp
    unfold ClusterCondition at hp ⊢
    rw [mul_comp]
    exact dvd_mul_of_dvd_left hp _
  | succ h ih =>
    change R × ℕ × List (JetTree R h) at node
    rcases node with ⟨y,m,children⟩
    obtain ⟨r,e,child⟩ := hp
    refine ⟨r*q.comp (C y+C π*X),?_,?_⟩
    · rw [mul_comp,e,mul_assoc]
    · intro c hc
      exact ih c _ _ (child c hc)

theorem JetTree.add (π : R) {h : ℕ} (node : JetTree R h) (p q : R[X])
    (hp : node.satisfies π p) (hq : node.satisfies π q) : node.satisfies π (p+q) := by
  induction h generalizing p q with
  | zero =>
    change R × ℕ at node
    rcases node with ⟨y,m⟩
    exact clusters_add π y 1 m hp hq
  | succ h ih =>
    change R × ℕ × List (JetTree R h) at node
    rcases node with ⟨y,m,children⟩
    obtain ⟨v,ev,cv⟩ := hp
    obtain ⟨w,ew,cw⟩ := hq
    refine ⟨v+w,?_,?_⟩
    · rw [add_comp,ev,ew,mul_add]
    · intro c hc
      exact ih c _ _ (cv c hc) (cw c hc)

theorem JetTree.remainder_iff (π : R) {h : ℕ} (node : JetTree R h) (T p : R[X])
    (hT : node.satisfies π T) :
    node.satisfies π (p %ₘ T) ↔ node.satisfies π p := by
  have d := JetTree.mul_right π node T (p /ₘ T) hT
  constructor
  · intro hr
    rw [←modByMonic_add_div p T]
    exact JetTree.add π node _ _ hr d
  · intro hp
    rw [modByMonic_eq_sub_mul_div,sub_eq_add_neg]
    apply JetTree.add π node _ _ hp
    rw [←mul_neg]
    exact JetTree.mul_right π node T _ hT

noncomputable def linearProduct (roots : List R) : R[X] :=
  (roots.map fun x => X-C x).prod

theorem linearProduct_append (a b : List R) :
    linearProduct (a++b)=linearProduct a*linearProduct b := by
  simp [linearProduct,List.map_append,List.prod_append]

theorem linearProduct_monic (roots : List R) : (linearProduct roots).Monic := by
  induction roots with
  | nil => simp [linearProduct]
  | cons x xs ih =>
    exact (monic_X_sub_C x).mul ih

theorem linearProduct_degree (roots : List R) : (linearProduct roots).natDegree=roots.length := by
  induction roots with
  | nil => simp [linearProduct]
  | cons x xs ih =>
    change ((X-C x)*linearProduct xs).natDegree=xs.length+1
    rw [natDegree_mul (X_sub_C_ne_zero _) (linearProduct_monic xs).ne_zero, natDegree_X_sub_C,ih,Nat.add_comm]

theorem linearProduct_chart (π y : R) (roots : List R) :
    (linearProduct (roots.map fun x => y+π*x)).comp (C y+C π*X)=
      C (π^roots.length)*linearProduct roots := by
  induction roots with
  | nil => simp [linearProduct]
  | cons x xs ih =>
    change ((X-C (y+π*x))*linearProduct (xs.map fun z => y+π*z)).comp (C y+C π*X)=
      C (π^(xs.length+1))*((X-C x)*linearProduct xs)
    have one : (X-C (y+π*x)).comp (C y+C π*X)=C π*(X-C x) := by
      rw [sub_comp,X_comp,C_comp,map_add,map_mul]
      ring
    rw [mul_comp,one,ih,pow_succ,map_mul]
    ring

private theorem linearProduct_child_dvd {T : Type*} (roots : T→ List R) (children : List T) (c : T)
    (here : c∈children) : linearProduct (roots c)∣linearProduct (children.flatMap roots) := by
  induction children with
  | nil => simp at here
  | cons b bs ih =>
    rw [List.flatMap_cons,linearProduct_append]
    rcases List.mem_cons.mp here with rfl | stay
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih stay) _

/-- The consistent tree admits a monic polynomial of exactly its root mass
satisfying all subtree constraints. The roots are realized by extending
children's sections and padding with copies of the initial residue. -/
theorem JetTree.monic_annihilator_chart (π : R) {h : ℕ} (T : JetTree R h)
    (good : T.consistent) :
    ∃ roots : List R,roots.length=T.mass ∧ T.satisfies π (linearProduct roots) ∧
      ∀ x∈roots,π∣x-T.center := by
  classical
  induction h with
  | zero =>
    change R × ℕ at T
    rcases T with ⟨y,m⟩
    let roots := (List.replicate m (0:R)).map (fun z => y+π*z)
    have chart (x : R) (hx : x∈roots) : π∣x-y := by
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨z,by ring⟩
    refine ⟨roots,by simp [roots,JetTree.mass],?_,chart⟩
    change ClusterCondition π y 1 m (linearProduct roots)
    unfold ClusterCondition
    rw [pow_one,show (linearProduct roots).comp (C y+C π*X)=_ from
      linearProduct_chart π y (List.replicate m (0:R))]
    simp
  | succ h ih =>
    change R × ℕ × List (JetTree R h) at T
    rcases T with ⟨y,m,children⟩
    have gl : (children.map JetTree.mass).sum≤ m := good.1
    have gc (c : JetTree R h) (hc : c∈children) := ih c (good.2 c hc)
    let sub (c : JetTree R h) : List R :=
      if hc : c∈children then Classical.choose (gc c hc) else []
    have props (c : JetTree R h) (hc : c∈children) :
        (sub c).length=c.mass ∧ c.satisfies π (linearProduct (sub c)) := by
      unfold sub
      rw [dif_pos hc]
      exact ⟨(Classical.choose_spec (gc c hc)).1,(Classical.choose_spec (gc c hc)).2.1⟩
    let extra := List.replicate (m-(children.map JetTree.mass).sum) (0:R)
    let localRoots := children.flatMap sub++extra
    have lengths : (children.flatMap sub).length=(children.map JetTree.mass).sum := by
      rw [List.length_flatMap]
      congr 1
      exact List.map_congr_left fun c hc => (props c hc).1
    have len : localRoots.length=m := by
      simp only [localRoots,extra,List.length_append,List.length_replicate,lengths]
      omega
    let roots := localRoots.map (fun z => y+π*z)
    have chart (x : R) (hx : x∈roots) : π∣x-y := by
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨z,by ring⟩
    refine ⟨roots,by simpa [roots,JetTree.mass] using len,?_,chart⟩
    change ∃ q,(linearProduct roots).comp (C y+C π*X)=C (π^m)*q ∧
      ∀ c∈children,c.satisfies π q
    refine ⟨linearProduct localRoots,?_,?_⟩
    · have e := linearProduct_chart π y localRoots
      rwa [len] at e
    · intro c hc
      have d : linearProduct (sub c)∣linearProduct localRoots := by
        unfold localRoots
        rw [linearProduct_append]
        exact dvd_mul_of_dvd_left (linearProduct_child_dvd sub children c hc) _
      obtain ⟨p,e⟩ := d
      rw [e]
      exact JetTree.mul_right π c _ p (props c hc).2


end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixTreeAnnihilator6407

-- merged module PrefixCRT6407
section Merged_PrefixCRT6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false

variable {R I : Type*} [CommRing R] [IsDomain R] [Fintype I]

/-- Recombine prescribed polynomial remainders with a single polynomial
below the degree of the product of the monic moduli. -/
theorem monic_crt (T r : I→ R[X]) (mono : ∀ i,(T i).Monic)
    (cop : Pairwise (fun i j => IsCoprime (T i) (T j)))
    (small : ∀ i,(r i).natDegree<(T i).natDegree)
    (pos : 0<(∏ i,T i).natDegree) :
    ∃! p : R[X], p.natDegree<(∏ i,T i).natDegree ∧ ∀ i,p %ₘ T i=r i := by
  classical
  let E (i : I) : R[X] := ∏ j ∈ Finset.univ.erase i,T j
  have copE (i : I) : IsCoprime (T i) (E i) := IsCoprime.prod_right fun j hj =>
    cop (Ne.symm (Finset.mem_erase.mp hj).1)
  choose u v bez using copE
  let p₀ : R[X] := ∑ i,v i*E i*r i
  have md (i : I) : T i∣p₀-r i := by
    have diag : T i∣v i*E i*r i-r i := by
      refine ⟨-(u i*r i),?_⟩
      calc
        _ = (v i*E i-1)*r i := by ring
        _ = (v i*E i-(u i*T i+v i*E i))*r i := by rw [bez]
        _ = _ := by ring
    have off : T i∣∑ j∈Finset.univ.erase i,v j*E j*r j := by
      apply Finset.dvd_sum
      intro j hj
      have h : i∈Finset.univ.erase j := Finset.mem_erase.mpr
        ⟨Ne.symm (Finset.mem_erase.mp hj).1,Finset.mem_univ _⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem T h) _) _
    have eq := Finset.sum_erase_add Finset.univ (fun i => v i*E i*r i) (Finset.mem_univ i)
    unfold p₀
    rw [←eq,add_sub_assoc]
    exact dvd_add off diag
  let P : R[X] := ∏ i,T i
  change 0< P.natDegree at pos
  have monoP : P.Monic := monic_prod_of_monic _ _ fun i _ => mono i
  let p := p₀ %ₘ P
  have lt : p.natDegree< P.natDegree := natDegree_modByMonic_lt p₀ monoP (fun eq => by rw [eq,natDegree_one] at pos; omega)
  have pmd (i : I) : p %ₘ T i=r i := by
    have d : T i∣p-p₀ :=
      (Finset.dvd_prod_of_mem T (Finset.mem_univ i)).trans (dvd_modByMonic_sub p₀ P)
    have total := dvd_add d (md i)
    rw [sub_add_sub_cancel] at total
    rw [modByMonic_eq_of_dvd_sub (mono i) total]
    exact (modByMonic_eq_self_iff (mono i)).2 (degree_lt_degree (small i))
  refine ⟨p,⟨lt,pmd⟩,?_⟩
  intro z hz
  have d : P∣z-p := Fintype.prod_dvd_of_coprime cop fun i => by
    have one := dvd_modByMonic_sub z (T i)
    have two := dvd_modByMonic_sub p (T i)
    rw [hz.2 i] at one
    rw [pmd i] at two
    have e := dvd_sub two one
    rwa [show r i-p-(r i-z)=z-p by ring] at e
  by_contra ne
  have nz : z-p≠0 := sub_ne_zero.mpr ne
  have le := natDegree_le_of_dvd d nz
  have lt' := (natDegree_sub_le z p).trans_lt (max_lt hz.1 lt)
  exact (not_lt_of_ge le) lt'

/-- Products of linear sections with pairwise distinct residue classes
give coprime moduli in the local coefficient ring. -/
theorem linearProduct_coprime (a b : List R)
    (units : ∀ x∈a,∀ y∈b,IsUnit (x-y)) :
    IsCoprime (linearProduct a) (linearProduct b) := by
  have one (x : R) (xs : List R) (h : ∀ y∈xs,IsUnit (x-y)) :
      IsCoprime (X-C x) (linearProduct xs) := by
    induction xs with
    | nil => exact ⟨0,1,by simp [linearProduct]⟩
    | cons y ys ih =>
      change IsCoprime (X-C x) ((X-C y)*linearProduct ys)
      exact (isCoprime_X_sub_C_of_isUnit_sub (h y (by simp))).mul_right
        (ih (fun z hz => h z (by simp [hz])))
  induction a with
  | nil => exact ⟨1,0,by simp [linearProduct]⟩
  | cons x xs ih =>
    change IsCoprime ((X-C x)*linearProduct xs) (linearProduct b)
    exact (one x b (units x (by simp))).mul_left
      (ih (fun z hz => units z (by simp [hz])))

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixCRT6407
end UnitOfPrefixCRT6407

-- Source unit PrefixSylvesterTransition6407.lean
section UnitOfPrefixSylvesterTransition6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500

variable {R I : Type*} [CommRing R] [IsDomain R]

noncomputable def vecPoly {d : ℕ} (v : Fin d→ R) : R[X] :=
  ∑ j : Fin d,monomial j.val (v j)

theorem vecPoly_zero (d : ℕ) : vecPoly (0 : Fin d→ R)=0 := by
  unfold vecPoly
  simp

theorem vecPoly_lt {d : ℕ} (v : Fin d→ R) (pos : 0< d) :
    (vecPoly v).natDegree< d := by
  apply (show (vecPoly v).natDegree≤ d-1 from ?_).trans_lt (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt i.isLt)






private theorem coeff_vecPoly_mul (p : R[X]) {d : ℕ} (v : Fin d→ R) (i : ℕ) :
    (vecPoly v*p).coeff i=
      ∑ j : Fin d,if j.val ≤ i then p.coeff (i-j.val)*v j else 0 := by
  unfold vecPoly
  rw [Finset.sum_mul,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val ≤ i
  · rw [if_pos h]
    conv_lhs => rw [←Nat.sub_add_cancel h]
    rw [coeff_monomial_mul,mul_comm]
  · rw [if_neg h,←C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_neg h,mul_zero]

theorem sylvester_coeff (f g : R[X]) (d e : ℕ)
    (fd : f.natDegree≤ d) (gd : g.natDegree≤ e)
    (u : Fin d→ R) (v : Fin e→ R) (i : Fin (d+e)) :
    (vecPoly u*g+vecPoly v*f).coeff i.val=
      ∑ j : Fin (d+e),sylvester f g d e i j*(j.addCases u v) := by
  have e₀ :
      (∑ j : Fin (d+e),sylvester f g d e i j*(j.addCases u v))=
        ∑ j : Fin d⊕Fin e,
          sylvester f g d e i (finSumFinEquiv j)*((finSumFinEquiv j).addCases u v) :=
    (Fintype.sum_equiv (finSumFinEquiv : (Fin d⊕Fin e)≃Fin (d+e)) _ _ (fun _ => rfl)).symm
  rw [e₀,Fintype.sum_sum_type,coeff_add,coeff_vecPoly_mul,coeff_vecPoly_mul]
  simp only [sylvester,Matrix.of_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
    Fin.addCases_left,Fin.addCases_right,Set.mem_Icc]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    by_cases past : j.val ≤ i.val
    · rw [if_pos past]
      by_cases within : i.val≤ j.val+e
      · rw [if_pos ⟨past,within⟩]
      · rw [if_neg (fun h => within h.2),zero_mul]
        rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i.val-j.val),zero_mul]
    · rw [if_neg past,if_neg (fun h => past h.1),zero_mul]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases past : j.val ≤ i.val
    · rw [if_pos past]
      by_cases within : i.val≤ j.val+d
      · rw [if_pos ⟨past,within⟩]
      · rw [if_neg (fun h => within h.2),zero_mul]
        rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i.val-j.val),zero_mul]
    · rw [if_neg past,if_neg (fun h => past h.1),zero_mul]

structure PolynomialBasisCertificate (π : R) (P : R[X]→ Prop) (d idx : ℕ) where
  matrix : Matrix (Fin d) (Fin d) R
  columns : ∀ j,P (vecPoly (fun i => matrix i j))
  spans : ∀ p : R[X],p.natDegree< d → P p →
    ∃ v : Fin d→ R,∀ i : Fin d,p.coeff i.val=∑ j,matrix i j*v j
  unit : R
  unit_isUnit : IsUnit unit
  det_eq : matrix.det=π^idx*unit

theorem budget_from_polynomial_bases (π : R) (pn : π≠0)
    (P Q : R[X]→ Prop) (pzero : P 0)
    (pq : ∀ a b : R[X],P a→ P b→ Q (a*b))
    (qadd : ∀ a b : R[X],Q a→ Q b→ Q (a+b))
    (f g : R[X]) (d e : ℕ) (dpos : 0< d) (epos : 0< e)
    (fd : f.natDegree≤ d) (gd : g.natDegree≤ e)
    (fTree : P f) (gTree : P g) (cost gain : ℕ)
    (left : PolynomialBasisCertificate π P d cost)
    (right : PolynomialBasisCertificate π P e cost)
    (out : PolynomialBasisCertificate π Q (d+e) (2*cost+gain)) :
    π^gain∣resultant f g d e := by
  let eqv : (Fin d⊕Fin e) ≃ Fin (d+e) := finSumFinEquiv
  let B := (Matrix.fromBlocks left.matrix (0:Matrix (Fin d) (Fin e) R)
    (0:Matrix (Fin e) (Fin d) R) right.matrix).reindex eqv eqv
  let u (j : Fin (d+e)) (k : Fin d) := B (eqv (.inl k)) j
  let v (j : Fin (d+e)) (k : Fin e) := B (eqv (.inr k)) j
  have uT (j : Fin (d+e)) : P (vecPoly (u j)) := by
    induction j using Fin.addCases with
    | left j =>
      have e : u (Fin.castAdd e j)=(fun i => left.matrix i j) := by
        funext i
        simp [u,B,eqv,Matrix.reindex_apply,Matrix.fromBlocks_apply₁₁]
      rw [e]
      exact left.columns j
    | right j =>
      have r : u (Fin.natAdd d j)=0 := by
        funext i
        simp [u,B,eqv,Matrix.reindex_apply,Matrix.fromBlocks_apply₁₂]
      rw [r,vecPoly_zero]
      exact pzero
  have vT (j : Fin (d+e)) : P (vecPoly (v j)) := by
    induction j using Fin.addCases with
    | left j =>
      have r : v (Fin.castAdd e j)=0 := by
        funext i
        simp [v,B,eqv,Matrix.reindex_apply,Matrix.fromBlocks_apply₂₁]
      rw [r,vecPoly_zero]
      exact pzero
    | right j =>
      have r : v (Fin.natAdd d j)=(fun i => right.matrix i j) := by
        funext i
        simp [v,B,eqv,Matrix.reindex_apply,Matrix.fromBlocks_apply₂₂]
      rw [r]
      exact right.columns j
  let M (j : Fin (d+e)) := vecPoly (u j)*g+vecPoly (v j)*f
  have Mp (j : Fin (d+e)) : (M j).natDegree< d+e := by
    have p := vecPoly_lt (u j) dpos
    have q := vecPoly_lt (v j) epos
    exact (natDegree_add_le _ _).trans_lt (max_lt
      (natDegree_mul_le.trans_lt (by omega)) (natDegree_mul_le.trans_lt (by omega)))
  have mt (j : Fin (d+e)) : Q (M j) :=
    qadd _ _ (pq _ _ (uT j) gTree) (pq _ _ (vT j) fTree)
  choose col hcol using fun j : Fin (d+e) => out.spans (M j) (Mp j) (mt j)
  let D : Matrix (Fin (d+e)) (Fin (d+e)) R := Matrix.of fun i j => col j i
  have eq : sylvester f g d e*B=out.matrix*D := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    dsimp only [D,Matrix.of_apply]
    rw [←hcol j i]
    have hs := sylvester_coeff f g d e fd gd (u j) (v j) i
    change _=(M j).coeff i.val
    rw [hs]
    apply Finset.sum_congr rfl
    intro k _
    induction k using Fin.addCases <;> simp [u,v,eqv]
  have det : B.det=π^(2*(cost))*(left.unit*right.unit) := by
    dsimp only [B]
    rw [Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,left.det_eq,right.det_eq]
    rw [two_mul,pow_add]
    ring
  exact lattice_budget_indices π pn (2*cost) gain (sylvester f g d e) B out.matrix D _ _
    (left.unit_isUnit.mul right.unit_isUnit) det out.det_eq eq


end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixSylvesterTransition6407

-- Source unit PrefixRootTransfer6407.lean
section UnitOfPrefixRootTransfer6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
local notation (priority := high) "X" => Polynomial.X

variable {R : Type*} [CommRing R] [IsDomain R]

theorem vecPoly_coeff {d : ℕ} (v : Fin d→ R) (i : Fin d) :
    (vecPoly v).coeff i.val=v i := by
  classical
  unfold vecPoly
  rw [finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ not
    simp only [coeff_monomial,Finsupp.single_apply,if_neg]
    have ne : i.val ≠ j.val := fun eq => not (Fin.ext eq.symm)
    simp [ne,Ne.symm ne]
  · simp

theorem vecPoly_recover {d : ℕ} (p : R[X]) (lt : p.natDegree< d) :
    vecPoly (fun j : Fin d => p.coeff j.val)=p := by
  classical
  apply Polynomial.ext
  intro j
  by_cases small : j< d
  · exact vecPoly_coeff _ ⟨j,small⟩
  · rw [show p.coeff j=0 from coeff_eq_zero_of_natDegree_lt (by omega)]
    unfold vecPoly
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    have ne : i.val≠j := by omega
    simp [coeff_monomial,Finsupp.single_apply,ne,Ne.symm ne]

/-- Normalize the constraints below a single root of mass m.
This identity gives a polynomial inverse for the normalized quotient. -/
theorem oneRootBasis_substitution (π y : R) (m : ℕ) (v : Fin m→ R) :
    (vecPoly ((oneRootBasis π y m m).mulVec v)).comp (C y+C π*X)=
      C (π^m)*vecPoly v := by
  classical
  have pol : vecPoly ((oneRootBasis π y m m).mulVec v)=
      ∑ j : Fin m,C (π^(m-j.val)*v j)*(X-C y)^j.val := by
    apply Polynomial.ext
    intro k
    by_cases lk : k< m
    · rw [show (vecPoly ((oneRootBasis π y m m).mulVec v)).coeff k=
          ((oneRootBasis π y m m).mulVec v) ⟨k,lk⟩ from vecPoly_coeff _ ⟨k,lk⟩]
      simp only [finsetSum_coeff,coeff_C_mul,Matrix.mulVec, dotProduct,oneRootBasis,Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · unfold vecPoly
      rw [finsetSum_coeff,finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro j _
      have ne : j.val≠k := by omega
      rw [coeff_monomial,Finsupp.single_apply,if_neg ne,coeff_C_mul]
      have deg : ((X-C y)^j.val : R[X]).natDegree=j.val := by simp [natDegree_pow]
      rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
  rw [pol,sum_comp]; unfold vecPoly; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have inner : (X-C y).comp (C y+C π*X)=C π*X := by
    rw [sub_comp,X_comp,C_comp]
    ring
  rw [mul_comp,C_comp,pow_comp,inner,mul_pow,←C_pow,←mul_assoc,←C_mul]
  rw [show monomial j.val (v j)=C (v j)*X^j.val from C_mul_X_pow_eq_monomial.symm,
    ←mul_assoc,←C_mul]
  congr 2
  rw [mul_right_comm,←pow_add,Nat.sub_add_cancel j.isLt.le]

/-- Span coordinates are equivalent to membership in the child conditions
after the normalized Taylor substitution. -/
theorem oneRootBasis_transfer (π y : R) (pn : π≠0) (m : ℕ) (children : R[X]→ Prop)
    (p : R[X]) (degree : p.natDegree< m) :
    (∃ q : R[X],p.comp (C y+C π*X)=C (π^m)*q ∧ children q) ↔
      ∃ v : Fin m→ R,
        p=vecPoly ((oneRootBasis π y m m).mulVec v) ∧ children (vecPoly v) := by
  constructor
  · rintro ⟨q,eq,child⟩
    have h : ClusterCondition π y 1 m p := by
      unfold ClusterCondition
      rw [pow_one]
      exact ⟨q,eq⟩
    obtain ⟨v,hv⟩ := oneRootBasis_span π y pn m m p degree h
    have e : p=vecPoly ((oneRootBasis π y m m).mulVec v) := by
      rw [←vecPoly_recover p degree]
      congr 1
      funext i
      exact hv i
    have qeq : q=vecPoly v := by
      have eq' := oneRootBasis_substitution π y m v
      rw [←e,eq] at eq'
      exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ pn)) eq'
    exact ⟨v,e,qeq ▸ child⟩
  · rintro ⟨v,rfl,child⟩
    exact ⟨vecPoly v,oneRootBasis_substitution π y m v,child⟩

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixRootTransfer6407

-- Source unit PrefixCRTCoordinates6407.lean
section UnitOfPrefixCRTCoordinates6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false

variable {R : Type*} [CommRing R] [IsDomain R]

noncomputable def vecPolyLinear (d : ℕ) : (Fin d→ R) →ₗ[R] R[X] where
  toFun := vecPoly
  map_add' u v := by
    unfold vecPoly
    simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' a u := by
    unfold vecPoly
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul,smul_monomial,RingHom.id_apply]

/-- Full-rank CRT coordinate change, with individual polynomial
remainders in the output blocks. -/
noncomputable def crtCoordinates {n : ℕ} (T : Fin n→ R[X]) :
    (Fin (∑ i,(T i).natDegree)→ R) →ₗ[R] (Fin (∑ i,(T i).natDegree)→ R) :=
  LinearMap.pi fun j =>
    let k := (finSigmaFinEquiv (n := fun i => (T i).natDegree)).symm j
    (lcoeff R k.2.val).comp ((modByMonicHom (T k.1)).comp (vecPolyLinear _))

theorem crtCoordinates_apply {n : ℕ} (T : Fin n→ R[X])
    (v : Fin (∑ i,(T i).natDegree)→ R) (i : Fin n) (j : Fin (T i).natDegree) :
    crtCoordinates T v (finSigmaFinEquiv ⟨i,j⟩) = ((vecPoly v) %ₘ T i).coeff j.val := by
  change ((vecPoly v) %ₘ T ((finSigmaFinEquiv (n := fun i => (T i).natDegree)).symm
    (finSigmaFinEquiv ⟨i,j⟩)).1).coeff _ = _
  rw [Equiv.symm_apply_apply]

theorem crtCoordinates_bijective {n : ℕ} (T : Fin n→ R[X])
    (mon : ∀ i,(T i).Monic) (cop : Pairwise fun i j => IsCoprime (T i) (T j))
    (pos : ∀ i,0<(T i).natDegree) (np : 0< n) :
    Function.Bijective (crtCoordinates T) := by
  classical
  let d := ∑ i,(T i).natDegree
  have deg : (∏ i,T i).natDegree=d := by
    rw [natDegree_prod Finset.univ T (fun i _ => (mon i).ne_zero)]
  have dp : 0< d := (pos ⟨0,np⟩).trans_le
    (Finset.single_le_sum (fun i _ => Nat.zero_le ((T i).natDegree)) (Finset.mem_univ (⟨0,np⟩ : Fin n)))
  have small (v : Fin d→ R) (i : Fin n) :
      ((vecPoly v) %ₘ T i).natDegree<(T i).natDegree :=
    natDegree_modByMonic_lt _ (mon i) (fun e => by have p := pos i; simp [e] at p)
  have small₀ (v : Fin d→ R) : (vecPoly v).natDegree<(∏ i,T i).natDegree := by
    rw [deg]
    exact vecPoly_lt v dp
  constructor
  · intro u v eq
    have re (i : Fin n) : (vecPoly u) %ₘ T i=(vecPoly v) %ₘ T i := by
      rw [←vecPoly_recover _ (small u i),←vecPoly_recover _ (small v i)]
      congr 1
      funext j
      exact (crtCoordinates_apply T u i j).symm.trans
        ((congrFun eq (finSigmaFinEquiv ⟨i,j⟩)).trans (crtCoordinates_apply T v i j))
    obtain ⟨p,_,unique⟩ := monic_crt T (fun i => (vecPoly u) %ₘ T i) mon cop (small u)
      (by rw [deg]; exact dp)
    have pe := (unique _ ⟨small₀ u,fun _ => rfl⟩).trans
      (unique _ ⟨small₀ v,fun i => (re i).symm⟩).symm
    funext i
    exact (vecPoly_coeff u i).symm.trans
      ((congrArg (fun p : R[X] => p.coeff i.val) pe).trans (vecPoly_coeff v i))
  · intro v
    let r (i : Fin n) : R[X] := vecPoly (fun j : Fin (T i).natDegree => v (finSigmaFinEquiv ⟨i,j⟩))
    obtain ⟨p,prop,_⟩ := monic_crt T r mon cop (fun i => vecPoly_lt _ (pos i))
      (by rw [deg]; exact dp)
    have lt : p.natDegree< d := by rw [←deg]; exact prop.1
    refine ⟨fun j : Fin d => p.coeff j.val,?_⟩
    funext j
    obtain ⟨⟨i,k⟩,rfl⟩ := (finSigmaFinEquiv (n := fun i => (T i).natDegree)).surjective j
    rw [crtCoordinates_apply,vecPoly_recover _ lt,prop.2]
    exact vecPoly_coeff _ k


end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixCRTCoordinates6407

-- Source unit PrefixMonicExtension6407.lean
section UnitOfPrefixMonicExtension6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
local notation (priority := high) "X" => Polynomial.X

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The unconstrained directions above `deg T` are multiples of a monic
annihilator T. The associated coordinate change has determinant one. -/
noncomputable def monicExtensionMatrix (T : R[X]) (d e : ℕ) :
    Matrix (Fin (d+e)) (Fin (d+e)) R :=
  Matrix.of fun i j => if j.val< d then if j.val=i.val then 1 else 0
    else (T*X^(j.val-d)).coeff i.val

theorem monicExtensionMatrix_det (T : R[X]) (mon : T.Monic)
    (d e : ℕ) (deg : T.natDegree=d) :
    (monicExtensionMatrix T d e).det=1 := by
  classical
  have degcol (j : Fin (d+e)) (hj : ¬ j.val< d) :
      (T*X^(j.val-d)).natDegree=j.val := by
    rw [natDegree_mul mon.ne_zero (pow_ne_zero _ X_ne_zero),natDegree_X_pow,deg]
    omega
  have up : (monicExtensionMatrix T d e).IsUpperTriangular := by
    intro i j gt
    have gt' : j.val < i.val := gt
    simp only [monicExtensionMatrix,Matrix.of_apply]
    split_ifs with h he
    · omega
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt ((degcol j h).trans_lt gt')
  rw [Matrix.det_of_isUpperTriangular up]
  have diag (j : Fin (d+e)) : monicExtensionMatrix T d e j j=1 := by
    simp only [monicExtensionMatrix,Matrix.of_apply,ite_self,if_true]
    split_ifs with h
    · rfl
    · have lc := (mon.mul (monic_X_pow (j.val-d))).leadingCoeff
      rw [←coeff_natDegree,degcol j h] at lc
      exact lc
  simp [diag]

theorem monicExtension_decompose (T p : R[X]) (mon : T.Monic)
    (d e : ℕ) (deg : T.natDegree=d) (pd : p.natDegree< d+e) (dpos : 0< d) :
    ∃ r v : R[X], r.natDegree< d ∧ (v=0 ∨ v.natDegree< e) ∧ p=r+T*v := by
  refine ⟨p %ₘ T,p /ₘ T,?_,?_,(modByMonic_add_div p T).symm⟩
  · rw [←deg]
    exact natDegree_modByMonic_lt p mon (fun h => by simp [h] at deg; omega)
  · by_cases zero : e=0
    · left
      apply (divByMonic_eq_zero_iff mon).2
      apply degree_lt_degree
      omega
    · right
      rw [natDegree_divByMonic p mon,deg]
      omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixMonicExtension6407

-- Source unit PrefixForestResultant6407.lean
section UnitOfPrefixForestResultant6407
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
structure CoordinateBasis (π : R) {d : ℕ} (P : (Fin d→ R)→ Prop) (total : ℕ) where
  M : Matrix (Fin d) (Fin d) R
  image : ∀ v,P v ↔ ∃ u,M.mulVec u=v
  unit : R
  isUnit_unit : IsUnit unit
  determinant : M.det=π^total*unit

noncomputable def CoordinateBasis.transport {π : R} {d total : ℕ}
    {P Q : (Fin d→ R)→ Prop} (old : CoordinateBasis π P total)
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

noncomputable def CoordinateBasis.root {π y : R} (pn : π≠0) {m total : ℕ} (pos : 0< m)
    (C₀ : R[X]→ Prop) (b : CoordinateBasis π (fun v : Fin m→ R => C₀ (vecPoly v)) total) :
    CoordinateBasis π
      (fun v : Fin m→ R => ∃ q : R[X],(vecPoly v).comp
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
    (v : ((i : Fin n) × Fin (d i))→ R) (i : Fin n) (j : Fin (d i)) :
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
    {P : ∀ i, (Fin (d i)→ R)→ Prop} {num : Fin n→ℕ}
    (b : ∀ i,CoordinateBasis π (P i) (num i)) :
    CoordinateBasis π (fun v => ∀ i,P i (fun j => v (finSigmaFinEquiv ⟨i,j⟩)))
      (∑ i,num i) := by
  classical
  let M := (Matrix.blockDiagonal' fun i => (b i).M).reindex finSigmaFinEquiv finSigmaFinEquiv
  have each (v : Fin (∑ i,d i)→ R) (i : Fin n) (j : Fin (d i)) :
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
    (T : Fin n→ R[X]) (mon : ∀ i,(T i).Monic) (cop : Pairwise fun i j => IsCoprime (T i) (T j))
    (pos : ∀ i,0<(T i).natDegree) (np : 0< n)
    (P : Fin n→ R[X]→ Prop) (num : Fin n→ℕ)
    (b : ∀ i,CoordinateBasis π (fun v : Fin (T i).natDegree→ R => P i (vecPoly v)) (num i)) :
    CoordinateBasis π (fun v : Fin (∑ i,(T i).natDegree)→ R =>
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
    (u : Fin d→ R) (v : Fin e→ R) (i : Fin (d+e)) :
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
    rw [if_neg (by omega : ¬ d+j.val< d),Nat.add_sub_cancel_left]
    rw [←C_mul_X_pow_eq_monomial]
    have eq : T*(C (v j)*Polynomial.X^j.val)=C (v j)*(T*Polynomial.X^j.val) := by ring
    rw [eq,coeff_C_mul,mul_comm]

private theorem monicExtension_vec (T : R[X]) (d e : ℕ)
    (mon : T.Monic) (deg : T.natDegree=d) (pos : 0< d)
    (u : Fin d→ R) (v : Fin e→ R) :
    vecPoly ((monicExtensionMatrix T d e).mulVec (fun j => j.addCases u v))=
      vecPoly u+T*vecPoly v := by
  have bound : (vecPoly u+T*vecPoly v).natDegree< d+e := by
    by_cases ep : 0< e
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
    (T : R[X]) (mono : T.Monic) (deg : T.natDegree=d) (pos : 0< d) (e : ℕ)
    (P : R[X]→ Prop) (b : CoordinateBasis π (fun v : Fin d→ R => P (vecPoly v)) total)
    (stable : ∀ p q : R[X],P (p+T*q)↔P p) :
    CoordinateBasis π (fun v : Fin (d+e)→ R => P (vecPoly v)) total := by
  classical
  let B := (Matrix.fromBlocks b.M (0:Matrix (Fin d) (Fin e) R) (0:Matrix (Fin e) (Fin d) R) (1:Matrix (Fin e) (Fin e) R)).reindex
    finSumFinEquiv finSumFinEquiv
  have detB : B.det=π^total*b.unit := by
    unfold B
    rw [Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,b.determinant]
  have bi (z : Fin (d+e)→ R) (u : Fin d→ R) (v : Fin e→ R)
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
      let u : Fin d→ R := fun i => x (Fin.castAdd e i)
      let v : Fin e→ R := fun i => x (Fin.natAdd d i)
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

def JetTree.cost : {h : ℕ}→ JetTree R h→ℕ
  | 0,node => triangle node.2
  | _+1,node => triangle node.2.1+(node.2.2.map JetTree.cost).sum

def JetTree.admissible (red : R→+*k) : {h : ℕ}→ JetTree R h→ Prop
  | 0,node => 0< node.2
  | _+1,node =>
    0< node.2.1 ∧ (node.2.2.map JetTree.mass).sum≤ node.2.1 ∧
      node.2.2.Pairwise (fun a b => red a.center≠red b.center) ∧
      ∀ child∈node.2.2,JetTree.admissible red child

theorem JetTree.admissible_mass (red : R→+*k) {h : ℕ} {T : JetTree R h}
    (good : T.admissible red) : 0< T.mass := by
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
    CoordinateBasis π (fun _ : Fin d→ R => True) 0 where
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
    (P : R[X]→ Prop) (eq : d=e)
    (b : CoordinateBasis π (fun v : Fin d→ R => P (vecPoly v)) idx) :
    CoordinateBasis π (fun v : Fin e→ R => P (vecPoly v)) idx := by
  subst e
  exact b

private noncomputable def forest_of_basis (π : R) (red : R→+*k) (redπ : red π=0)
    (units : ∀ x,red x≠0→ IsUnit x) {h n : ℕ} (F : Fin n→ JetTree R h)
    (good : ∀ i,(F i).admissible red)
    (distinct : Pairwise fun i j => red (F i).center≠red (F j).center)
    (D : ℕ) (le : (∑ i,(F i).mass)≤ D)
    (b : ∀ i,CoordinateBasis π (fun v : Fin (F i).mass→ R =>
      (F i).satisfies π (vecPoly v)) (F i).cost) :
    CoordinateBasis π (fun v : Fin D→ R => ∀ i,(F i).satisfies π (vecPoly v))
      (∑ i,(F i).cost) := by
  classical
  by_cases nz : 0< n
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
    have bb (i : Fin n) : CoordinateBasis π (fun v : Fin (T i).natDegree→ R =>
        (F i).satisfies π (vecPoly v)) (F i).cost := by
      exact CoordinateBasis.resize ((F i).satisfies π) (deg i).symm (b i)
    let M := ∑ i,(T i).natDegree
    have bd : M≤ D := by simp [M,deg,le]
    have MP : 0< M := (pos ⟨0,nz⟩).trans_le
      (Finset.single_le_sum (fun i _ => Nat.zero_le ((T i).natDegree)) (Finset.mem_univ (⟨0,nz⟩ : Fin n)))
    have col (v : Fin M→ R) :
        (∀ i,(F i).satisfies π (vecPoly v %ₘ T i)) ↔
          ∀ i,(F i).satisfies π (vecPoly v) :=
      forall_congr' fun i => (F i).remainder_iff π (T i) _ (satisfies i)
    let c := CoordinateBasis.crt T mon (fun _ _ ne => cop _ _ ne) pos nz
      (fun i => (F i).satisfies π) (fun i => (F i).cost) bb
    let cc : CoordinateBasis π (fun v : Fin M→ R => ∀ i,(F i).satisfies π (vecPoly v))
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
    (units : ∀ x,red x≠0→ IsUnit x) {h n : ℕ} (F : Fin n→ JetTree R h)
    (good : ∀ i,(F i).admissible red)
    (distinct : Pairwise fun i j => red (F i).center≠red (F j).center)
    (D : ℕ) (le : (∑ i,(F i).mass)≤ D) :
    CoordinateBasis π (fun v : Fin D→ R => ∀ i,(F i).satisfies π (vecPoly v))
      (∑ i,(F i).cost) := by
  induction h generalizing n D with
  | zero =>
    apply forest_of_basis π red redπ units F good distinct D le
    intro i
    let node := F i
    change R × ℕ at node
    let m := node.2
    let y := node.1
    have pos : 0< m := good i
    let b := CoordinateBasis.root (y := y) pn pos (fun _ => True) (CoordinateBasis.free π m)
    have e (v : Fin m→ R) :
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
    have pos : 0< m := hi.1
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
    have cap : (∑ j,(G j).mass)≤ m := by rw [sum_eq]; exact hi.2.1
    let childBasis := ih G kg kdis m cap
    let b := CoordinateBasis.root (y := y) pn pos
      (fun q => ∀ j,(G j).satisfies π q) childBasis
    have e (v : Fin m→ R) :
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

def JetTree.squareMass : {h : ℕ}→ JetTree R h→ℕ
  | 0,t => t.2^2
  | _+1,t => t.2.1^2+(t.2.2.map JetTree.squareMass).sum

def JetTree.double : {h : ℕ}→ JetTree R h→ JetTree R h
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
    change 0< t.2 at ad
    change 0<2*t.2
    omega
  | succ h ih =>
    change 0< t.2.1 ∧ _ at ad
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
    (P : R[X]→ Prop) (B : CoordinateBasis π (fun v : Fin n→ R => P (vecPoly v)) idx) :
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
    (red : R→+*k) (redπ : red π=0) (units : ∀ x,red x≠0→ IsUnit x)
    {h n : ℕ} (F : Fin n→ JetTree R h)
    (ad : ∀ i,(F i).admissible red)
    (separated : Pairwise fun i j => red (F i).center≠red (F j).center)
    (f g : R[X]) (d e : ℕ) (dp : 0< d) (ep : 0< e)
    (fd : f.natDegree≤ d) (gd : g.natDegree≤ e)
    (fits_d : (∑ i,(F i).mass)≤ d) (fits_e : (∑ i,(F i).mass)≤ e)
    (hf : ∀ i,(F i).satisfies π f) (hg : ∀ i,(F i).satisfies π g) :
    π^(∑ i,(F i).squareMass)∣resultant f g d e := by
  let P (p : R[X]) := ∀ i,(F i).satisfies π p
  let Q (p : R[X]) := ∀ i,(F i).double.satisfies π p
  let b₁ := (forestBasis π pn red redπ units F ad separated d fits_d).polynomial P
  let b₂ := (forestBasis π pn red redπ units F ad separated e fits_e).polynomial P
  have a₂ (i : Fin n) : (F i).double.admissible red := JetTree.double_admissible red _ (ad i)
  have sep₂ : Pairwise fun i j => red (F i).double.center≠red (F j).double.center := by
    simpa only [JetTree.double_center] using separated
  have le₂ : (∑ i,(F i).double.mass)≤ d+e := by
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
end UnitOfPrefixForestResultant6407
