import ProximityPrize.SubmissionLower.Residue87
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
