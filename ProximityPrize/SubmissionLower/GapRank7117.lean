import ProximityPrize.SubmissionLower.GapJets7117
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Lift.Strip
open Polynomial Finset Module
open K1_14 (L)
open K1_14_1 (PoleData)
open scoped Classical
variable {ι : Type} [Fintype ι] {h s : ℕ}

private theorem short {A B : Type} [AddCommGroup A] [Module L A] [FiniteDimensional L A]
    [AddCommGroup B] [Module L B] [FiniteDimensional L B]
    (F : A →ₗ[L] B) (h : finrank L B < finrank L A) :
    ∃ u : A, u ≠ 0 ∧ F u = 0 := by
  have ha := F.finrank_range_add_finrank_ker
  have hb := F.range.finrank_le.trans_lt h
  have hn : 0 < finrank L (LinearMap.ker F) :=
    Nat.pos_of_ne_zero fun he => by rw [he,add_zero] at ha; exact hb.ne ha
  obtain ⟨u,hu⟩ := finrank_pos_iff_exists_ne_zero.mp hn
  exact ⟨u.val,fun h => hu (Subtype.ext h),LinearMap.mem_ker.mp u.property⟩

private theorem available (f : ι → L[X] →ₗ[L] L) (t : Finset ℕ) (ht : t.card ≤ 2) :
    ∃ u : L[X], u ≠ 0 ∧ u.natDegree ≤ Fintype.card ι + 2 ∧ (∀ i, f i u = 0) ∧
      (∀ j ∈ t, u.coeff j = 0) := by
  let d := Fintype.card ι + 3
  let g : ι ⊕ ↥t → L[X] →ₗ[L] L := Sum.elim f (fun i => lcoeff L i.val)
  let F : degreeLT L d →ₗ[L] (ι ⊕ ↥t → L) := (LinearMap.pi g).comp (degreeLT L d).subtype
  have hc : finrank L (ι ⊕ ↥t → L) < finrank L (degreeLT L d) := by
    rw [(degreeLTEquiv L d).finrank_eq,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_sum,Fintype.card_coe]
    unfold d
    omega
  obtain ⟨u,hu,hf⟩ := short F hc
  have hx : (u.val : L[X]) ≠ 0 := fun e => hu (Subtype.ext e)
  have he : ∀ i, g i u.val = 0 := fun i => congrFun hf i
  exact ⟨_,hx,Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hx).mpr
    (mem_degreeLT.mp u.property)),fun i => he (.inl i),fun j hj => he (.inr ⟨j,hj⟩)⟩

private theorem highest (f : ι → L[X] →ₗ[L] L) (t : Finset ℕ) (ht : t.card ≤ 2) :
    ∃ u : L[X], u ≠ 0 ∧ u.natDegree ≤ Fintype.card ι + 2 ∧ (∀ i, f i u = 0) ∧
      (∀ j ∈ t, u.coeff j = 0) ∧
      ∀ v : L[X], v ≠ 0 → v.natDegree ≤ Fintype.card ι + 2 → (∀ i, f i v = 0) →
        (∀ j ∈ t, v.coeff j = 0) → v.coeff u.natDegree = 0 → v.natDegree < u.natDegree := by
  let Q := fun n => ∃ u : L[X], u ≠ 0 ∧ (∀ i, f i u = 0) ∧ (∀ j ∈ t,u.coeff j = 0) ∧ u.natDegree = n
  obtain ⟨w,hw,hd,hf,ht'⟩ := available f t ht
  have hq : Q w.natDegree := ⟨w,hw,hf,ht',rfl⟩
  obtain ⟨u,hu,a,b,e⟩ := Nat.findGreatest_spec hd hq
  refine ⟨u,hu,e.trans_le (Nat.findGreatest_le _),a,b,?_⟩
  intro v hv hdv hf' ht'' hh
  have le := (Nat.le_findGreatest hdv (show Q v.natDegree from ⟨v,hv,hf',ht'',rfl⟩)).trans_eq e.symm
  refine le.lt_of_ne ?_
  intro eq
  rw [← eq,coeff_natDegree] at hh
  exact leadingCoeff_ne_zero.mpr hv hh

private theorem three (f : ι → L[X] →ₗ[L] L) :
    ∃ u v w : L[X], u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      u.natDegree < v.natDegree ∧ v.natDegree < w.natDegree ∧ w.natDegree ≤ Fintype.card ι + 2 ∧
      (∀ i, f i u = 0) ∧ (∀ i, f i v = 0) ∧ (∀ i, f i w = 0) := by
  obtain ⟨w,hw,dw,fw,_,top⟩ := highest f ∅ (by simp)
  obtain ⟨v,hv,dv,fv,vw,mid⟩ := highest f {w.natDegree} (by simp)
  obtain ⟨u,hu,du,fu,uh⟩ := available f {v.natDegree,w.natDegree}
    (by exact (card_insert_le ..).trans (by simp))
  exact ⟨u,v,w,hu,hv,hw,mid u hu du fu
    (fun j hj => uh j (mem_insert_of_mem hj)) (uh _ (by simp)),
    top v hv dv fv (by simp) (vw _ (by simp)),dw,fu,fv,fw⟩

/-- The two distinct-root sets have the same cardinality. -/
structure Pack (D : PoleData h) (s : ℕ) where
  roots : Fin 2 → Finset L
  e : Fin 2 → L → ℕ
  size : ∀ i, (roots i).card = s
  positive : ∀ i x, x ∈ roots i → 0 < e i x
  split : ∀ i, D.block i = ∏ x ∈ roots i, pt x ^ e i x
  total : ∀ i, ∑ x ∈ roots i, e i x = h
  const : ∀ i, (D.constant i).natDegree = 0
  slope : ∀ i, (D.slope i).natDegree = 0

namespace Pack
variable {D : PoleData h} (p : Pack D s)

abbrev Index := Σ i : Fin 2, Σ x : ↥(p.roots i), Fin (p.e i x-1)

theorem count : Fintype.card p.Index = 2*(h-s) := by
  have hh (i) : (∑ x : ↥(p.roots i), (p.e i x-1)) = h-s := by
    change (∑ x ∈ (p.roots i).attach, (p.e i x.val-1)) = _
    rw [sum_attach (p.roots i) (fun x => p.e i x-1)]
    have hz := sum_congr (s₁:=p.roots i) rfl (fun x hx => Nat.sub_add_cancel (show 1 ≤ p.e i x from p.positive i x hx))
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,p.size,p.total] at hz
    omega
  simp only [Index,Fintype.card_sigma,Fintype.card_fin,hh]
  simp

def condition (R : L[X]) (j : p.Index) : L[X] →ₗ[L] L :=
  let i := j.1
  let x := j.2.1.val
  let O := D.offset i
  let t := (lcoeff L (j.2.2.val+1)).comp (taylor x)
  (O.eval x • t - t O • (leval x)).comp (LinearMap.mulLeft L R)

theorem unit (i : Fin 2) (x : L) (hx : x ∈ p.roots i) :
    (D.offset i).eval x ≠ 0 ∧ (D.constant i).eval x ≠ 0 := by
  have h0 : (D.block i).eval x = 0 := by
    rw [p.split,eval_prod]
    exact prod_eq_zero hx (by rw [eval_pow];simp [pt,p.positive i x hx |>.ne'])
  obtain ⟨a,b,hab⟩ := D.determinant i
  have ht := congrArg (eval x) hab
  rw [eval_add,eval_mul,eval_mul,eval_mul,h0,mul_zero,add_zero,eval_one] at ht
  exact mul_ne_zero_iff.mp ((mul_ne_zero_iff.mp (ht.symm ▸ one_ne_zero : (eval x a)*(eval x (D.offset i)*eval x (D.constant i)) ≠ 0)).2)

def Mirrors (U : L[X]) := ∀ i x, x ∈ p.roots i →
    ∃ a : L, pt x ^ p.e i x ∣ U - C a * D.offset i

theorem mirrors {V R : L[X]} (hv : ∀ j, p.condition R j V = 0) : p.Mirrors (R*V) := by
  intro i x hx
  let O := D.offset i
  let a := (R*V).eval x / O.eval x
  have hn : O.eval x ≠ 0 := (p.unit i x hx).1
  refine ⟨a,(X_sub_C_pow_dvd_iff_hasseDeriv_eval_eq_zero _ _ _).mpr ?_⟩
  intro j hj
  cases j with
  | zero =>
    simp only [hasseDeriv_zero,LinearMap.id_apply,eval_sub,eval_mul,eval_C]
    unfold a O
    rw [eval_mul,div_mul_cancel₀ _ hn,sub_self]
  | succ j =>
    let q : p.Index := ⟨i,⟨x,hx⟩,⟨j,by change j < p.e i x-1;omega⟩⟩
    have he : O.eval x * (taylor x (R*V)).coeff (j+1) -
        (taylor x O).coeff (j+1) * (R*V).eval x = 0 := hv q
    rw [← taylor_coeff,← smul_eq_C_mul,map_sub,map_smul,coeff_sub,Polynomial.coeff_smul,smul_eq_mul]
    change (taylor x (R*V)).coeff (j+1) - a * (taylor x O).coeff (j+1) = 0
    unfold a
    field_simp
    linear_combination he


/-- The hit locator may be multiplied by any polynomial in the kernel
of the alignment conditions. Its codimension is at most twice the
number of excess root multiplicities in one block. -/
theorem directions (R : L[X]) (hr : R ≠ 0) (hr₂ : 2 ≤ R.natDegree)
    {d : ℕ} (hd : R.natDegree+2*(h-s)+2 ≤ d) :
    ∃ U V W : L[X], 2 ≤ U.natDegree ∧ U.natDegree < V.natDegree ∧
      V.natDegree < W.natDegree ∧ W.natDegree ≤ d ∧
      ∀ a b c : L, R ∣ a • U + b • V + c • W ∧
        (a • U + b • V + c • W).natDegree ≤ d ∧
        p.Mirrors (a • U + b • V + c • W) := by
  obtain ⟨u,v,w,hu,hv,hw,uv,vw,dw,fu,fv,fw⟩ := three (p.condition R)
  rw [p.count] at dw
  have ht : (R*u).natDegree < (R*v).natDegree := by
    rw [natDegree_mul hr hu,natDegree_mul hr hv]
    omega
  have ht' : (R*v).natDegree < (R*w).natDegree := by
    rw [natDegree_mul hr hv,natDegree_mul hr hw]
    omega
  have bound : (R*w).natDegree ≤ d := by
    rw [natDegree_mul hr hw]
    omega
  refine ⟨R*u,R*v,R*w,by rw [natDegree_mul hr hu];omega,ht,ht',bound,?_⟩
  intro a b c
  have size : (a • (R*u) + b • (R*v) + c • (R*w)).natDegree ≤ d := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_smul_le _ _).trans (by omega)
      · exact (natDegree_smul_le _ _).trans (by omega)
    exact (natDegree_smul_le _ _).trans bound
  refine ⟨?_,size,?_⟩
  · simp only [← mul_smul_comm,← mul_add]
    exact dvd_mul_right _ _
  simp only [← mul_smul_comm,← mul_add]
  apply p.mirrors
  intro j
  simp only [map_add,map_smul,fu,fv,fw,smul_zero,add_zero]
end Pack
end Atlas71.Lift.Strip
end
