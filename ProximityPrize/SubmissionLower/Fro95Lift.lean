import ProximityPrize.SubmissionLower.Fro95Axes

/-! Raise one row for each initial monomial to power m, then translate
by all exponents below m in every variable. Different pivot exponents
give disjoint translates. This yields m^4 times the original dimension,
with an additive box allowance of only (4m,6m,m). -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace Fro95
open Koala6979.Part41 Koala6979.Part41.Pivot87
open Koala6978.Jet4.Subcase2bCore
open MvPolynomial Finset Module
open K1_13 (InBox Shape)
noncomputable section
variable {K ι:Type*} [Field K]
local notation "R" => MvPolynomial (Fin 4) K
local notation "q" => K1.p

theorem topLinear {A:Type*} [Fintype A] (row:A → R) (exp:A → Exp)
    (hin:Function.Injective exp) (h:∀i,Top 1 (row i) (exp i)) :
    LinearIndependent K row:=by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hn
  obtain ⟨j,hj,hmax⟩:=Finset.exists_max_image (univ.filter fun k=>c k≠0)
    (fun k=>key 1 (exp k)) ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  have he:=congrArg (fun z:R=>z.coeff (exp j)) hc
  change (∑ i,c i • row i).coeff _=(0:R).coeff _ at he
  rw [MvPolynomial.coeff_sum,Finset.sum_eq_single j] at he
  · simp only [coeff_smul,smul_eq_mul] at he
    exact (mul_ne_zero (mem_filter.mp hj).2 (mem_support_iff.mp (h j).mem)) he
  · intro l _ hl
    by_cases hz:c l=0
    · simp [hz]
    have hm:exp j ∉ (row l).support:=by
      intro hx
      have le: key 1 (exp l) ≤ key 1 (exp j):=hmax l (mem_filter.mpr ⟨mem_univ _,hz⟩)
      exact hl (hin (key_inj 1 (le_antisymm le ((h l).highest _ hx))))
    simp [coeff_smul,notMem_support_iff.mp hm]
  · simp

def Leading (V:Submodule K (MvPolynomial (Fin 4) K)) : Set Exp:=
  {e|∃ W∈V,Top 1 W e}

theorem topBound (V:Submodule K (MvPolynomial (Fin 4) K)) [Fintype (Leading V)] :
    finrank K V ≤ Fintype.card (Leading V):=by
  classical
  let L : V →ₗ[K] (Leading V → K):={
    toFun f z:=f.val.coeff z.val
    map_add' f g:=by ext z;simp
    map_smul' c f:=by ext z;simp}
  have inj:Function.Injective L:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro f he
    apply Subtype.ext
    by_contra hn
    obtain ⟨e,hm⟩:=top_exists 1 hn
    exact mem_support_iff.mp hm.mem (congrFun he ⟨e,f.val,f.property,hm⟩)
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

variable (D:Surfaces K ι) {J:Columns} {k m:ℕ}
abbrev Step (m:ℕ) := Fin 4 → Fin m
def ofStep (i:Step m) :Exp:=Finsupp.equivFunOnFinite.symm (fun j=>(i j).val)
theorem ofStep_apply (i:Step m) (j:Fin 4):(ofStep i) j=(i j).val:=by simp [ofStep]
theorem step_top (i:Step m) : Top 1 (monomial (ofStep i) (1:K)) (ofStep i):=by
  constructor
  · simp
  intro z hz
  simp at hz
  rw [hz]

theorem translateInj (hm:0<m) (A:Set Exp) :
    Function.Injective (fun z:A × Step m => m • z.1.val + ofStep z.2):=by
  rintro ⟨e,v⟩ ⟨f,w⟩ h
  have ch (i:Fin 4):m*e.val i+(v i).val=m*f.val i+(w i).val:=by
    have hh:=congrArg (fun z:Exp=>z i) h
    simpa [ofStep_apply,smul_eq_mul] using hh
  have prod (i:Fin 4):e.val i=f.val i:=by
    have h':=congrArg (· /m) (ch i)
    simpa only [Nat.mul_add_div hm,Nat.div_eq_of_lt (v i).isLt,Nat.div_eq_of_lt (w i).isLt,add_zero] using h'
  refine Prod.ext (Subtype.ext (Finsupp.ext prod)) ?_
  funext i
  apply Fin.ext
  exact Nat.add_left_cancel (by simpa only [prod] using ch i : m*f.val i+(v i).val=m*f.val i+(w i).val)

structure Fits (m:ℕ) (r:Shape):Prop where
  b:32164*m≤q*(r.b+1)
  j:13926*m≤q*(r.j+1)
  t:4321*m≤q*(r.t+1)
def generous (m:ℕ) :Shape:=⟨32164*m-4,13926*m-6,4321*m-1⟩
def exactRoom (m:ℕ) :Submodule K (MvPolynomial (Fin 4) K):=
  Box4Submodule K (32164*m-4) (13926*m-6) (4321*m-1)

theorem Fits.room {m:ℕ} {r:Shape} (fit:Fits m r):exactRoom (K:=K) m≤room r:=by
  intro f hf
  obtain ⟨hb,hj,ht⟩:=mem_box4Submodule_iff.mp hf
  have a:=fit.b
  have b:=fit.j
  have c:=fit.t
  apply mem_box4Submodule_iff.mpr
  exact ⟨hb.trans (by omega),hj.trans (by omega),ht.trans (by omega)⟩

theorem Fits.mul {r:Shape} (mfit:Fits m r) (W:R) {e:Exp} (h:Top 1 W e)
    (hr:InBox (shape4 W) (scaled bank m)) (v:Step m):
    W * monomial (ofStep v) (1:K) ∈ exactRoom m:=by
  have hd:=shape4_mul_eq h.ne (step_top (K:=K) v).ne
  have h0:(shape4 (monomial (ofStep v) (1:K))).b=bw (ofStep v):=by
    rw [shape4_b_eq,(step_top v).weight,wb]
  have supp:(monomial (ofStep v) (1:K)).support={ofStep v}:=by ext z;simp [eq_comm]
  have h1:(shape4 (monomial (ofStep v) (1:K))).j=jw (ofStep v):=by
    change weightedTotalDegree Fin.val _=_
    rw [weightedTotalDegree]
    simp [supp,wj]
  have h2:(shape4 (monomial (ofStep v) (1:K))).t=(ofStep v) 3:=by
    rw [shape4_t_eq,weightedTotalDegree]
    simp [supp,wt]
  apply mem_box4Submodule_iff.mpr
  rw [hd.1,hd.2.1,hd.2.2,h0,h1,h2]
  have a:=mfit.b
  have b:=mfit.j
  have c:=mfit.t
  simp only [InBox,scaled,bank,bw,jw,ofStep_apply] at hr ⊢
  omega

theorem amplify (hb:BankColumns J) (k m:ℕ) (hm:0<m) {r:Shape} (fit:Fits m r):
    ∃ V:Submodule K (Jets K), Module.Finite K V ∧ V≤exactRoom m ∧
       (∀ f∈V,OnAll D (k*m) f) ∧ ranks D J k * m^4 ≤ Module.finrank K V:=by
  classical
  let A:=Leading (layer D J k)
  letI : Fintype A:=Fintype.ofInjective
    (fun e:A => (⟨e.val,by
      obtain ⟨W,hW,he⟩:=e.property
      exact ((mem_layer D).mp hW).1 he.mem⟩ : J))
    (fun _ _ h=>Subtype.ext (congrArg (fun e:J=>e.val) h))
  have hh (e:A) : Hit D k bank 1 m (m • e.val):=by
    obtain ⟨W,hW,he⟩:=e.property
    apply Hit.times
    refine ⟨W,he,?_,?_⟩
    · simpa only [InBox,scaled,bank,one_mul,mul_one] using
        mem_box4Submodule_iff.mp (layer_box D hb k hW)
    · simpa only [mul_one] using ((mem_layer D).mp hW).2
  unfold Hit at hh
  choose z ht hp ho using hh
  let row : A × Step m → R:=fun v=>z v.1 * monomial (ofStep v.2) (1:K)
  let V:=Submodule.span K (Set.range row)
  have lin:LinearIndependent K row:=topLinear row _ (translateInj hm A)
    (fun v=>(ht v.1).mul (step_top v.2))
  refine ⟨V,Module.Finite.span_of_finite K (Set.finite_range row),?_,?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact fit.mul _ (ht v.1) (hp v.1) v.2
  · intro f hf i hi
    have _:=D.prime i hi
    refine Submodule.span_induction (p:=fun f _=>MemSymbolicPower (D.P i) (k*m) f)
        ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨v,rfl⟩
      unfold row MemSymbolicPower
      rw [map_mul]
      exact Ideal.mul_mem_right _ _ (ho v.1 i hi)
    · unfold MemSymbolicPower
      rw [map_zero]
      exact Ideal.zero_mem _
    · intro f g _ _ hf hg
      unfold MemSymbolicPower
      rw [map_add]
      exact Ideal.add_mem _ hf hg
    · intro c f _ hf
      unfold MemSymbolicPower
      rw [MvPolynomial.smul_eq_C_mul,map_mul]
      exact Ideal.mul_mem_left _ _ hf
  · dsimp only [V]
    rw [finrank_span_eq_card lin,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (topBound (layer D J k))
end
end Fro95
