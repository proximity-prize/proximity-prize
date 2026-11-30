import ProximityPrize.SubmissionBinaryLower.PrefixLatticeBudget6407
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Taylor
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
    by_cases jle : j≤m
    · have d := h j
      rw [show m=j+(m-j) by omega,pow_add,mul_comm ((taylor y p).coeff j)] at d
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ pn)).mp d
    · rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
      exact one_dvd _
  · intro h j
    by_cases jle : j≤m
    · rw [show m=j+(m-j) by omega,pow_add,mul_comm ((taylor y p).coeff j)]
      exact mul_dvd_mul dvd_rfl (h j)
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : m≤j)) _

noncomputable def oneRootBasis (π y : R) (m D : ℕ) : Matrix (Fin D) (Fin D) R :=
  Matrix.of fun i j => π^(m-j.val)*(((X-C y)^j.val).coeff i.val)

private theorem diagonal_sum (m D : ℕ) (mD : m≤D) :
    (∑ j : Fin D,(m-j.val))=triangle m := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => m-j)]
  have cut : (∑ j∈Finset.range D,(m-j))=∑ j∈Finset.range m,(m-j) := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr mD)
    intro j _ not
    exact Nat.sub_eq_zero_of_le (by have : ¬j<m := fun h => not (Finset.mem_range.mpr h); omega)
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

theorem oneRootBasis_det (π y : R) (m D : ℕ) (mD : m≤D) :
    (oneRootBasis π y m D).det=π^(triangle m) := by
  have upper : (oneRootBasis π y m D).IsUpperTriangular := by
    intro i j hi
    change j.val < i.val at hi
    unfold oneRootBasis
    rw [Matrix.of_apply]
    have deg : ((X-C y)^j.val : R[X]).natDegree≤j.val := by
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
    (p : R[X]) (degree : p.natDegree<D) (cap : ClusterCondition π y 1 m p) :
    ∃ v : Fin D→R,∀ i : Fin D,p.coeff i.val=
      ∑ j : Fin D,oneRootBasis π y m D i j*v j := by
  have divis := (one_root_condition π y pn m p).mp cap
  choose v hv using fun j : Fin D => divis j.val
  have td : (taylor y p).natDegree<D := (natDegree_taylor _ _).trans_lt degree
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
def JetTree (R : Type*) : ℕ→Type _
  | 0 => R × ℕ
  | h+1 => R × ℕ × List (JetTree R h)

def JetTree.center : {h : ℕ}→JetTree R h→R
  | 0,node => node.1
  | _+1,node => node.1

def JetTree.mass : {h : ℕ}→JetTree R h→ℕ
  | 0,node => node.2
  | _+1,node => node.2.1

def JetTree.consistent : {h : ℕ}→JetTree R h→Prop
  | 0,_ => True
  | _+1,node =>
      (node.2.2.map JetTree.mass).sum≤node.2.1 ∧
        ∀ child∈node.2.2,JetTree.consistent child

noncomputable def JetTree.satisfies (π : R) : {h : ℕ}→JetTree R h→R[X]→Prop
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

private theorem linearProduct_child_dvd {T : Type*} (roots : T→List R) (children : List T) (c : T)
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
    have gl : (children.map JetTree.mass).sum≤m := good.1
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
theorem monic_crt (T r : I→R[X]) (mono : ∀ i,(T i).Monic)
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
  change 0<P.natDegree at pos
  have monoP : P.Monic := monic_prod_of_monic _ _ fun i _ => mono i
  let p := p₀ %ₘ P
  have lt : p.natDegree<P.natDegree := natDegree_modByMonic_lt p₀ monoP (fun eq => by rw [eq,natDegree_one] at pos; omega)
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
