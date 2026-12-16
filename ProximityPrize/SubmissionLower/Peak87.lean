import ProximityPrize.SubmissionLower.Sweep87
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

variable {w:Weight} {V U:Submodule F (Jets F)} {h:ℕ}
def Peaks (V:Submodule F (Jets F)) (w:Weight) (h:ℕ) : Set Exp :=
  { e | h<Finsupp.weight w e ∧ ∃ Q∈V,Top w Q e }

theorem rank_of_small [Module.Finite F V] [Module.Finite F U]
    (low:∀ Q∈V,Q.weightedTotalDegree w≤h → Q∈U)
    {A:Type*} [Fintype A] (code:Peaks V w h → A) (inj:Function.Injective code) :
    Module.finrank F V ≤ Module.finrank F U + Fintype.card A :=by
  classical
  · letI : Fintype (Peaks V w h):=Fintype.ofInjective code inj
    let L : V →ₗ[F] (Peaks V w h → F) := {
      toFun Q e:=Q.val.coeff e.val
      map_add' x y:=by ext e;simp
      map_smul' a x:=by ext e;simp }
    have null (Q: L.ker):Q.val.val∈U:=by
      apply low _ Q.val.property
      by_cases hn:Q.val.val=0
      · simp [hn,weightedTotalDegree]
      obtain ⟨e,he⟩:=top_exists w hn
      rw [he.weight]
      by_contra! hgt
      have hl:=LinearMap.mem_ker.mp Q.property
      exact mem_support_iff.mp he.mem (congrFun hl ⟨e,hgt,Q.val.val,Q.val.property,he⟩)
    let I:L.ker →ₗ[F] U:= {
      toFun Q:=⟨_,null Q⟩
      map_add' _ _:=rfl
      map_smul' _ _:=rfl }
    have hi:Function.Injective I:=fun _ _ he=>Subtype.ext (Subtype.ext (congrArg (fun q:U=>q.val) he))
    have hr:=Submodule.finrank_le L.range
    rw [Module.finrank_pi] at hr
    rw [← L.finrank_range_add_finrank_ker,add_comm]
    exact Nat.add_le_add (LinearMap.finrank_le_finrank_of_injective hi)
      (hr.trans (Fintype.card_le_of_injective code inj))


def Count (V:Submodule F (Jets F)) (w:Weight) (h n:ℕ) : Prop :=
  ∃ (A:Type) (i:Fintype A),@Fintype.card A i≤n ∧ ∃ f:Peaks V w h → A,Function.Injective f

theorem Count.le [Module.Finite F V] [Module.Finite F U]
    (low:∀ Q∈V,Q.weightedTotalDegree w≤h → Q∈U) {n:ℕ} (a:Count V w h n):
    Module.finrank F V ≤ Module.finrank F U+n:=by
  obtain ⟨A,i,hc,c,hc'⟩:=a
  exact (rank_of_small low c hc').trans (Nat.add_le_add_left hc _)

theorem Count.relax {n m:ℕ} (a:Count V w h n) (le:n≤m) :Count V w h m:=by
  obtain ⟨A,i,hc,c⟩:=a
  exact ⟨A,i,hc.trans le,c⟩

theorem Count.null (hh:∀ e:Peaks V w h, False) :Count V w h 0:=by
  refine ⟨Fin 0,inferInstance,by simp,fun x=>(hh x).elim,?_⟩
  exact fun x _ _=>(hh x).elim

theorem Count.box {m n o p:ℕ} (a b c d:Exp→ℕ)
    (bound:∀ e:Peaks V w h,a e<m ∧ b e<n ∧ c e<o ∧ d e<p)
    (inj:∀ e f:Peaks V w h,a e=a f→b e=b f→c e=c f→d e=d f→e.val=f.val):
    Count V w h (m*n*o*p):=by
  refine ⟨Fin m × Fin n × Fin o × Fin p,inferInstance,by simp [mul_assoc],fun e=>
    (⟨_,(bound e).1⟩,⟨_,(bound e).2.1⟩,⟨_,(bound e).2.2.1⟩,⟨_,(bound e).2.2.2⟩),?_⟩
  intro e f hf
  simp only [Prod.mk.injEq,Fin.mk.injEq] at hf
  exact Subtype.ext (inj e f hf.1 hf.2.1 hf.2.2.1 hf.2.2.2)

variable {k:ℕ} {x:Shape}
structure Supply (D:Surfaces F ι) (k:ℕ) (x:Shape) (V:Submodule F (Jets F)) where
  mul:Jets F
  div:Jets F
  ne:mul≠0
  nz:div≠0
  ready:∀ Q∈V,Q≠0 → ∃ W:Jets F,mul*Q=div*W ∧ InBox (shape4 W) x ∧ OnAll D k W

theorem Supply.lift (s:Supply D k x V) (w:Weight):
    ∃ c a:Exp,∀ e∈V,∀ f,Top w e f → ∃ t,Hit D k x w 1 t ∧
      ∀ i:Fin 4,t i+a i=f i+c i:=by
  obtain ⟨c,hc⟩:=top_exists w s.ne
  obtain ⟨a,ha⟩:=top_exists w s.nz
  refine ⟨c,a,fun Q hQ f hf=>?_⟩
  obtain ⟨W,hw,hb,ho⟩:=s.ready Q hQ hf.ne
  have hn:W≠0:=by
    intro hz
    rw [hz,mul_zero] at hw
    exact (hc.mul hf).ne hw
  obtain ⟨t,ht⟩:=top_exists w hn
  have hi:=hc.mul hf
  rw [hw] at hi
  have hj:=ha.mul ht
  have he:=key_inj w (le_antisymm (hi.highest _ hj.mem) (hj.highest _ hi.mem))
  refine ⟨t,⟨W,ht,?_,?_⟩,?_⟩
  · simpa only [InBox,scaled,one_mul] using hb
  · simpa only [mul_one] using ho
  · intro i
    have :=DFunLike.congr_fun he i
    simp only [Finsupp.add_apply] at this
    omega

private theorem eq_of_close {a b d:ℕ} (h:a%d=b%d)
    (ha:a+d>b) (hb:b+d>a) :a=b:=by
  have ha':=Nat.mod_add_div a d
  have hb':=Nat.mod_add_div b d
  rcases lt_trichotomy (a/d) (b/d) with hlt|heq|hgt
  · have :=Nat.mul_le_mul_left d hlt
    rw [Nat.mul_succ] at this
    omega
  · rw [heq] at ha'
    omega
  · have :=Nat.mul_le_mul_left d hgt
    rw [Nat.mul_succ] at this
    omega

theorem Supply.pin (s:Supply D k x V) (hx:x.b≤32160)
    {i:Fin 4} {u:Axis} (gu:u.Good) (miss:¬ Slide D k x w i u) (h:ℕ) :
    (u.gain=0 → ∀ e:Peaks V w h, False) ∧
    ∀ e f:Peaks V w h, (∀ j>i,e.val j=f.val j) →
      e.val i%u.span=f.val i%u.span → e.val i=f.val i:=by
  obtain ⟨c,a,hc⟩:=s.lift w
  have move (e:Peaks V w h) :∃ t,Hit D k x w 1 t ∧ ∀ i:Fin 4,t i+a i=e.val i+c i:=by
    obtain ⟨Q,hQ,hf⟩:=e.property.2
    exact hc Q hQ _ hf
  have near (e f:Peaks V w h) (fix:∀ j>i,e.val j=f.val j):e.val i+u.span>f.val i:=by
    by_contra! h
    apply miss
    obtain ⟨y,hy,ey⟩:=move e
    obtain ⟨z,hz,ez⟩:=move f
    apply Slide.of_pair gu hx hy hz
    · have h1:=ey i
      have h2:=ez i
      omega
    · intro j hj
      have h1:=ey j
      have h2:=ez j
      rw [fix j hj] at h1
      omega
  constructor
  · intro hz e
    obtain ⟨_,hx,_⟩:=move e
    exact miss (Slide.pass hz hx)
  intro e f fix hmod
  exact eq_of_close hmod (near e f fix) (near f e (fun j hj=>(fix j hj).symm))

theorem exte {e f:Exp} (h0:e 0=f 0) (h1:e 1=f 1) (h2:e 2=f 2) (h3:e 3=f 3):e=f:=by
  ext i
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> assumption

end
end Koala6979.Part41.Pivot87
