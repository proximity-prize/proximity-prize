import ProximityPrize.SubmissionLower.Residue87

section MergedSweep87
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

/-- Move a bounded arithmetic progression until its remainder clears a prescribed threshold. -/
theorem progress {p r d n:ℕ} (h: d+r≤p) (hp:0<p) (hn:r≤n*d) (x:ℕ) :
    ∃ i≤n,r≤(x+i*d)%p:=by
  by_cases hx:r≤x%p
  · exact ⟨0,Nat.zero_le _,by simpa using hx⟩
  have hex : ∃ i:ℕ,r≤x%p+i*d:=⟨n,hn.trans (Nat.le_add_left _ _)⟩
  let i:=Nat.find hex
  have hi:r≤x%p+i*d:=Nat.find_spec hex
  have hu:i≤n:=Nat.find_min' hex (hn.trans (Nat.le_add_left _ _))
  have hz:0 < i:=Nat.pos_of_ne_zero (fun e=>by rw [e,zero_mul,add_zero] at hi;exact hx hi)
  have he:¬r≤x%p+(i-1)*d:=Nat.find_min hex (show i-1 < i by omega)
  rw [Nat.sub_mul,one_mul] at he
  have hb:x%p+i*d<p:=by omega
  refine ⟨i,hu,?_⟩
  rwa [← Nat.mod_add_mod,Nat.mod_eq_of_lt hb]

structure Axis where
  copies:ℕ
  gain:ℕ
  span:ℕ

def Axis.Good (u:Axis):Prop:=
  1≤u.span ∧ u.gain≤u.copies*u.span ∧ u.gain+32160≤K1.p

variable {k:ℕ} {x:Shape} {w:Weight}

def Slide (D:Surfaces F ι) (k:ℕ) (x:Shape) (w:Weight) (i:Fin 4) (u:Axis):Prop:=
  ∃ base:Exp,∀ a:ℕ,∃ e:Exp,Hit D k x w u.copies e ∧
    u.gain≤(a+e i)%K1.p ∧ ∀ j>i,e j=base j

theorem Slide.of_pair {i:Fin 4} {u:Axis} (hu:u.Good) (hx:x.b≤32160)
    {e f:Exp} (he:Hit D k x w 1 e) (hf:Hit D k x w 1 f)
    (hd:e i+u.span≤f i) (hs:∀ j>i,e j=f j) :
    Slide D k x w i u:=by
  refine ⟨u.copies • e,?_⟩
  intro a
  let d:=f i-e i
  have hf':f i≤32160:=by
    obtain ⟨V,h,hV,_⟩:=hf
    have :=(held h.mem hV).1
    simp only [bw,scaled,one_mul] at this
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3:=by omega
    rcases hi with rfl|rfl|rfl|rfl <;> omega
  have hn:u.gain≤u.copies*d:=hu.2.1.trans (Nat.mul_le_mul_left _ (by unfold d;omega))
  have hm:=hu.2.2
  obtain ⟨t,th,step⟩:=progress (show d+u.gain≤K1.p by unfold d;omega)
    k1_p_prime.pos hn (a+u.copies*e i)
  refine ⟨(u.copies-t) • e+t • f,?_,?_,?_⟩
  · have :=(he.times (u.copies-t)).add (hf.times t)
    rwa [Nat.sub_add_cancel th] at this
  · have hq:f i=e i+d:=by unfold d;omega
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hq,Nat.mul_add,Nat.sub_mul]
    have :=Nat.mul_le_mul_right (e i) th
    rw [show a+(u.copies*e i-t*e i+(t*e i+t*d))=a+u.copies*e i+t*d by omega]
    exact step
  · intro j hj
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hs j hj,← Nat.add_mul,
      Nat.sub_add_cancel th]

theorem Slide.pass {i:Fin 4} {u:Axis} (h:u.gain=0) {e:Exp} (he:Hit D k x w 1 e):
    Slide D k x w i u:=by
  refine ⟨_,fun _=>⟨_,he.times u.copies,?_,fun _ _=>rfl⟩⟩
  rw [h];exact Nat.zero_le _

structure Plan where
  low:Axis
  two:Axis
  three:Axis

def Plan.a (s:Plan):ℕ:=s.low.copies+s.two.copies+s.three.copies
def Plan.Valid (s:Plan) (i:Fin 4) (k:ℕ) (x r:Shape):Prop:=
  2*K1.p≤k*s.a ∧ x.b≤32160 ∧ s.low.Good ∧ s.two.Good ∧ s.three.Good ∧
  s.a*x.b<K1.p*(r.b+1)+(s.low.gain+s.two.gain+s.three.gain) ∧
  s.a*x.j<K1.p*(r.j+1)+(i.val*s.low.gain+2*s.two.gain+3*s.three.gain) ∧
  s.a*x.t<K1.p*(r.t+1)+s.three.gain

theorem Plan.chart [CharP F K1.p] (hht:∀ i ∈ D.T,(D.P i).height=2)
    {r:Shape} {s:Plan} {i:Fin 4} (hi:i<2) (hs:s.Valid i k x r)
    (h1:Slide D k x w i s.low) (h2:Slide D k x w 2 s.two) (h3:Slide D k x w 3 s.three):
    Chart85 D r:=by
  obtain ⟨b,hb⟩:=h1
  obtain ⟨c,hc⟩:=h2
  obtain ⟨_,hd⟩:=h3
  obtain ⟨z,hz,hz3,_⟩:=hd (b 3+c 3)
  obtain ⟨y,hy,hy2,hy3⟩:=hc (b 2+z 2)
  obtain ⟨v,hv,hv1,hv2⟩:=hb (y i+z i)
  have p3:s.three.gain≤residue (v+y+z) 3:=by
    simp only [residue,Finsupp.add_apply,hv2 3 (by omega),hy3 3 (by decide)]
    exact hz3
  have p2:s.two.gain≤residue (v+y+z) 2:=by
    simp only [residue,Finsupp.add_apply,hv2 2 hi]
    rwa [show b 2+y 2+z 2=b 2+z 2+y 2 by omega]
  have p1:s.low.gain≤residue (v+y+z) i:=by
    simp only [residue,Finsupp.add_apply]
    rwa [show v i+y i+z i=y i+z i+v i by omega]
  obtain ⟨ha,_,_,_,_,hB,hJ,hT⟩:=hs
  apply ((hv.add hy).add hz).chart hht ha (r:=r)
  · apply lt_of_lt_of_le hB
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega
  · apply lt_of_lt_of_le hJ
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp only [Fin.val_zero,Fin.val_one,zero_mul,one_mul] <;> omega
  · exact hT.trans_le (Nat.add_le_add_left p3 _)

end
end Koala6979.Part41.Pivot87

end MergedSweep87

section MergedPeak87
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

end MergedPeak87
