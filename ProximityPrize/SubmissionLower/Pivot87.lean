import ProximityPrize.SubmissionLower.Cap86
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Koala6979.Part41.Pivot87
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}

abbrev Exp := Fin 4 →₀ ℕ
abbrev Weight := Fin 4 → ℕ
def order : MonomialOrder (Fin 4) := MonomialOrder.lex
def key (w:Weight) : Exp →+ Lex (ℕ × order.syn) where
  toFun e := toLex (Finsupp.weight w e, order.toSyn e)
  map_zero' := by simp
  map_add' x y := by simp only [map_add];rfl

theorem key_inj (w:Weight):Function.Injective (key w):=by
  intro x y he
  exact order.toSyn.injective (congrArg (fun z=> (ofLex z).2) he)

structure Top (w:Weight) (Q:Jets F) (e:Exp) : Prop where
  mem:e∈Q.support
  highest:∀ f∈Q.support,key w f ≤ key w e

variable {w:Weight} {Q R:Jets F} {e f:Exp}

theorem top_exists (w:Weight) (hn:Q≠0) :∃ e,Top w Q e:=by
  obtain ⟨e,he,hmax⟩:=Finset.exists_max_image _ (key w) (support_nonempty.mpr hn)
  exact ⟨e,he,hmax⟩

theorem Top.weight (h:Top w Q e):Q.weightedTotalDegree w=Finsupp.weight w e:=by
  apply le_antisymm _ (le_weightedTotalDegree _ h.mem)
  apply Finset.sup_le
  intro z hz
  exact Prod.Lex.monotone_fst _ _ (h.highest z hz)

theorem Top.ne (h:Top w Q e):Q≠0:=support_nonempty.mp ⟨_,h.mem⟩

theorem Top.mul (h:Top w Q e) (g:Top w R f) :Top w (Q*R) (e+f):=by
  classical
  constructor
  · rw [mem_support_iff,coeff_mul,Finset.sum_eq_single (e,f)]
    · exact mul_ne_zero (mem_support_iff.mp h.mem) (mem_support_iff.mp g.mem)
    · rintro ⟨a,b⟩ hab hneq
      simp only [Finset.mem_antidiagonal] at hab
      by_cases ha:a ∈ Q.support
      · by_cases hb:b ∈ R.support
        · exfalso
          have equ:key w a + key w b =key w e + key w f:=by rw [← map_add,hab,map_add]
          have ie:key w e≤key w a:=by
            apply le_of_add_le_add_right (a:=key w f)
            rw [← equ]
            exact add_le_add le_rfl (g.highest _ hb)
          have ae:=key_inj w (le_antisymm (h.highest _ ha) ie)
          subst a
          exact hneq (by rw [add_left_cancel hab])
        · simp only [notMem_support_iff.mp hb,mul_zero]
      · simp only [notMem_support_iff.mp ha,zero_mul]
    · simp
  · intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul Q R hz)
    rw [map_add,map_add]
    exact add_le_add (h.highest _ ha) (g.highest _ hb)

theorem Top.pow (h:Top w Q e) (n:ℕ) :Top w (Q^n) (n • e):=by
  induction n with
  | zero =>
    simp only [pow_zero,zero_smul]
    constructor <;> simp
  | succ n ih =>
    rw [pow_succ,succ_nsmul]
    exact ih.mul h

def scaled (x:Shape) (n:ℕ):Shape:=⟨n*x.b,n*x.j,n*x.t⟩
def Hit (D:Surfaces F ι) (k:ℕ) (x:Shape) (w:Weight) (n:ℕ) (e:Exp):Prop:=
  ∃ Q:Jets F,Top w Q e ∧ InBox (shape4 Q) (scaled x n) ∧ OnAll D (k*n) Q
variable {k n m:ℕ} {x:Shape}
theorem Hit.add (h:Hit D k x w n e) (g:Hit D k x w m f) :
    Hit D k x w (n+m) (e+f):=by
  obtain ⟨U,hu,hb,ho⟩:=h
  obtain ⟨V,hv,hc,hp⟩:=g
  refine ⟨U*V,hu.mul hv,?_,?_⟩
  · have :=shape4_mul_eq hu.ne hv.ne
    simp only [InBox,scaled,add_mul] at hb hc ⊢
    omega
  · intro i hi
    have _:=D.prime i hi
    have h1:=ho i hi
    have h2:=hp i hi
    unfold MemSymbolicPower at h1 h2 ⊢
    rw [map_mul,mul_add,pow_add]
    exact Ideal.mul_mem_mul h1 h2
theorem Hit.zero : Hit D k x w 0 0:=by
  refine ⟨1,⟨by simp,by simp⟩,?_,?_⟩
  · simp [InBox,scaled,shape4,weightedTotalDegree]
  · intro i hi
    have _:=D.prime i hi
    simp [MemSymbolicPower]
theorem Hit.times (h:Hit D k x w 1 e) (n:ℕ) :Hit D k x w n (n • e):=by
  induction n with
  | zero => rw [zero_smul];exact Hit.zero
  | succ n ih =>rw [succ_nsmul]; exact ih.add h

def bw (e:Exp):ℕ:=e 0+e 1+e 2+e 3
def jw (e:Exp):ℕ:=e 1+2*e 2+3*e 3

theorem wb (e:Exp):Finsupp.weight (1:Weight) e=bw e:=by
  simp [bw,Finsupp.weight_eq_sum,Fin.sum_univ_succ,Nat.add_assoc]

theorem wj (e:Exp):Finsupp.weight (Fin.val:Weight) e=jw e:=by
  simp [jw,Finsupp.weight_eq_sum,Fin.sum_univ_succ]
  <;> ring

theorem wt (e:Exp):Finsupp.weight (Pi.single (3:Fin 4) (1:ℕ)) e=e 3:=by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_succ,Pi.single_apply]

theorem held (he:e∈Q.support) (h:InBox (shape4 Q) x) :
    bw e≤x.b ∧ jw e≤x.j ∧ e 3≤x.t:=by
  unfold InBox at h
  rw [shape4_b_eq,shape4_t_eq] at h
  rw [← wb,← wj,← wt]
  exact ⟨(le_weightedTotalDegree _ he).trans h.1,(le_weightedTotalDegree _ he).trans h.2.1,
      (le_weightedTotalDegree _ he).trans h.2.2⟩

end
end Koala6979.Part41.Pivot87
