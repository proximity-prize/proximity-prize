import ProximityPrize.SubmissionLower.Wedge89
set_option autoImplicit false
set_option maxRecDepth 18000
set_option Elab.async false
set_option maxHeartbeats 2500000
namespace Koala6979.Part41.Pivot87
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}

variable {V:Submodule F (Jets F)} {x r:Shape} {k:ℕ}

def minus (c x:Shape):Shape:=⟨c.b-x.b,c.j-x.j,c.t-x.t⟩
def within (V:Submodule F (Jets F)) (x c:Shape):Submodule F (Jets F):=
  let y:=minus c x
  V ⊓ Box4Submodule F y.b y.j y.t

structure Frame (D:Surfaces F ι) (k:ℕ) (x:Shape) (V:Submodule F (Jets F)) where
  mul:Jets F
  div:Jets F
  ne:mul≠0
  nz:div≠0
  push:∀ Q∈V,Q≠0 → ∃ W:Jets F,mul*Q=div*W ∧ OnAll D k W ∧
    (shape4 W).b≤(shape4 Q).b+x.b ∧ (shape4 W).j≤(shape4 Q).j+x.j ∧
      (shape4 W).t≤(shape4 Q).t+x.t

theorem band_box (x c:Shape) (Q:Jets F) (h:Q∈within V x c):InBox (shape4 Q) (minus c x):=
  mem_box4Submodule_iff.mp h.2

instance in_finite [Module.Finite F V] (x c:Shape):Module.Finite F (within V x c):=
  Submodule.finiteDimensional_of_le (show within V x c≤V from inf_le_left)

def Frame.atBox (g:Frame D k x V) {c:Shape} (hx:InBox x c):Supply D k c (within V x c) where
  mul:=g.mul
  div:=g.div
  ne:=g.ne
  nz:=g.nz
  ready:=by
    intro Q hQ hn
    obtain ⟨W,hw,ho,hb,hj,ht⟩:=g.push Q hQ.1 hn
    have hu:=band_box x c Q hQ
    refine ⟨W,hw,?_,ho⟩
    simp only [InBox,minus] at hx hu ⊢
    omega

theorem in_trans {x y z:Shape} (hx:InBox x y) (hy:InBox y z):InBox x z:=
  ⟨hx.1.trans hy.1,hx.2.1.trans hy.2.1,hx.2.2.trans hy.2.2⟩

variable [CharP F K1.p]
theorem Frame.core (g:Frame D k x V) (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    (hs:0<k) (ht:k≤766) (hx:InBox x (cut r k 0 0)) :
    Module.finrank F (within V x (cut r k 0 0))=0:=by
  suffices hh:within V x (cut r k 0 0)=⊥ by rw [hh,finrank_bot]
  apply eq_bot_iff.mpr
  intro Q hQ
  rw [Submodule.mem_bot]
  by_contra hn
  obtain ⟨W,hw,hb,ho⟩:=(g.atBox hx).ready Q hQ hn
  have hw':W≠0:=by
    intro hz
    rw [hz,mul_zero] at hw
    exact mul_ne_zero g.ne hn hw
  rw [cut_zero] at hb
  exact no (common_block D hht (mult_ok hs ht).2 hw' ho hb |> fun hh=> by
    obtain ⟨G,hG,hg,hp⟩:=hh
    exact ⟨G,hG,in_trans hg (box_ok86 r k).2,hp⟩)

theorem Frame.jstep [Module.Finite F V] (g:Frame D k x V)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    {m j l:ℕ} (hx:InBox x (cut r k m j)) {p:Plan}
    (valid:p.Valid 0 k (cut r k m j) r) (hz:p.low.gain=0) :
    Module.finrank F (within V x (cut r k m j)) ≤
      Module.finrank F (within V x (cut r k m l))+
      Jsum (minus (cut r k m j) x) ((cut r k m l).j-x.j) p:=by
  have v:=triJ (k:=k) (x:=cut r k m j) hht no _ ((cut r k m l).j-x.j) (band_box (V:=V) x (cut r k m j))
  refine Count.le ?_ (v (g.atBox hx) valid hz)
  intro Q hQ h
  have u:=band_box x _ Q hQ
  refine ⟨hQ.1,mem_box4Submodule_iff.mpr ?_⟩
  simp only [InBox,minus,cut] at u h ⊢
  exact ⟨u.1,h,u.2.2⟩

theorem Frame.bstep [Module.Finite F V] (g:Frame D k x V)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    {b j l:ℕ} (hx:InBox x (cut r k b j)) {p:Plan}
    (valid:p.Valid 1 k (cut r k b j) r) :
    Module.finrank F (within V x (cut r k b j)) ≤
      Module.finrank F (within V x (cut r k l j))+
      Bsum (minus (cut r k b j) x) ((cut r k l j).b-x.b) p:=by
  have v:=triB (k:=k) (x:=cut r k b j) hht no _ ((cut r k l j).b-x.b) (band_box (V:=V) x (cut r k b j))
  refine Count.le ?_ (v (g.atBox hx) valid)
  intro Q hQ h
  have u:=band_box x _ Q hQ
  refine ⟨hQ.1,mem_box4Submodule_iff.mpr ?_⟩
  simp only [InBox,minus,cut,shape4_b_eq] at u h ⊢
  exact ⟨h,u.2.1,u.2.2⟩

def solo1 (a:ℕ):Plan:=⟨useN a,nop,nop⟩
def solo2 (a:ℕ):Plan:=⟨nop,useN a,nop⟩
def pair13 (a:ℕ) (g:Region):Plan:=
  let m:=splitN a ⟨g.len,g.c,g.a,g.b⟩
  ⟨useN m,nop,useN (a-m)⟩

private theorem solo1_valid {k:ℕ} (r:Shape) (hs:0<k) (ht:k≤766):
    (solo1 (mult86 k)).Valid 1 k (cut r k 1 1) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  have hb:=side_lt r.b (mult86 k) 32160 1
  have hj:=side_lt r.j (mult86 k) 13920 1
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(solo1 (mult86 k)).a=mult86 k:=by
    simp only [Plan.a,solo1,nop,useN];omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,useN_ok (by omega:0<mult86 k),(by unfold Axis.Good;decide:nop.Good),(by unfold Axis.Good;decide:nop.Good),?_,?_,?_⟩
  · simpa only [cut,nop,solo1,useN,Fin.val_one,one_mul,zero_mul,add_zero] using hb
  · simpa only [cut,nop,solo1,useN,Fin.val_one,one_mul,zero_mul,add_zero,mul_zero] using hj
  · simpa only [cut,nop,solo1,useN,Fin.val_one,one_mul,zero_mul,add_zero] using hh

private theorem solo2_valid {k:ℕ} (r:Shape) (hs:0<k) (ht:k≤766):
    (solo2 (mult86 k)).Valid 0 k (cut r k 1 2) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  have hb:=side_lt r.b (mult86 k) 32160 1
  have hj:=side_lt r.j (mult86 k) 13920 2
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(solo2 (mult86 k)).a=mult86 k:=by
    simp only [Plan.a,solo2,nop,useN];omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,(by unfold Axis.Good;decide:nop.Good),useN_ok (by omega:0<mult86 k),(by unfold Axis.Good;decide:nop.Good),?_,?_,?_⟩
  all_goals simp only [cut,nop,solo2,useN,Fin.val_one,Fin.val_zero] <;> omega

private theorem solo3_valid {k:ℕ} (r:Shape) (hs:0<k) (ht:k≤766):
    (solo (mult86 k)).Valid 0 k (cut r k 1 3) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  have hb:=side_lt r.b (mult86 k) 32160 1
  have hj:=side_lt r.j (mult86 k) 13920 3
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(solo (mult86 k)).a=mult86 k:=by
    simp only [Plan.a,solo,nop,useN];omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,(by unfold Axis.Good;decide:nop.Good),(by unfold Axis.Good;decide:nop.Good),useN_ok (by omega:0<mult86 k),?_,?_,?_⟩
  all_goals simp only [cut,nop,solo,useN,Fin.val_one,Fin.val_zero] <;> omega

private theorem pair13_valid {k:ℕ} (r:Shape) (s:Region) (hs:0<k) (ht:k≤766):
    (pair13 (mult86 k) s).Valid 1 k (cut r k 2 4) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  obtain ⟨hm,hk⟩:=splitN_ok hl ⟨s.len,s.c,s.a,s.b⟩
  have hb:=side_lt r.b (mult86 k) 32160 2
  have hj:=side_lt r.j (mult86 k) 13920 4
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(pair13 (mult86 k) s).a=mult86 k:=by
    simp only [Plan.a,pair13,nop,useN];omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,useN_ok hm,(by unfold Axis.Good;decide:nop.Good),useN_ok (by omega:0<mult86 k-splitN (mult86 k) ⟨s.len,s.c,s.a,s.b⟩),?_,?_,?_⟩
  all_goals simp only [cut,nop,pair13,useN,Fin.val_one,Fin.val_zero] <;> omega

def bp89 (u:Shape):Region:=⟨1,c3 u,bi u 2,0⟩
def jp89 (u:Shape) (h:ℕ):Region:=⟨1,0,jthree u h,jtwo u h⟩

def useHalf89 (a:ℕ):Axis:=⟨a,(spare+1)/2,((spare+1)/2-1)/a+1⟩
theorem useHalf_ok {a:ℕ} (h:0<a):(useHalf89 a).Good:=by
  refine ⟨Nat.succ_pos _,?_,by change (spare+1)/2+32160 ≤ K1.p;decide⟩
  let e:=(spare+1)/2
  change e ≤ a*((e-1)/a+1)
  have :=Nat.mod_add_div (e-1) a
  have :=Nat.mod_lt (e-1) h
  rw [Nat.mul_add,mul_one]
  omega

def half2 (n:ℕ):Plan:=⟨nop,useHalf89 n,nop⟩
def doubled89 (s:Region):Region:=⟨0,0,2*s.b,s.c⟩
def half23 (n:ℕ) (s:Region):Plan:=
  let m:=splitN n (doubled89 s)
  ⟨nop,useHalf89 m,useN (n-m)⟩
def tp89 (u:Shape):Region:=⟨0,bi u 2,bi u 1,c3 u⟩
def first89 (n:ℕ) (s:Region):ℕ:=(n-3)*s.a/(s.a+s.b+s.c)+1
def second89 (n:ℕ) (s:Region):ℕ:=(n-3)*s.b/(s.a+s.b+s.c)+1
def triple89 (n:ℕ) (s:Region):Plan:=
  ⟨useN (first89 n s),useN (second89 n s),useN (n-first89 n s-second89 n s)⟩
theorem triple_ok89 {n:ℕ} (s:Region) (h:3≤n):first89 n s+second89 n s<n:=by
  let z:=s.a+s.b+s.c
  let x:=(n-3)*s.a
  let y:=(n-3)*s.b
  have bound:x/z+y/z≤n-3:=by
    by_cases hz:z=0
    · simp [hz]
    apply (Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz))
    rw [mul_add,mul_comm z (n-3)]
    refine (Nat.add_le_add (Nat.mul_div_le x z) (Nat.mul_div_le y z)).trans ?_
    unfold x y z
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  change x/z+1+(y/z+1)<n
  omega

private theorem half2_valid {k:ℕ} (r:Shape) (hs:0<k) (ht:k≤766):
    (half2 (mult86 k)).Valid 0 k (cut r k 0 1) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  have hb:=side_lt r.b (mult86 k) 32160 0
  have hj:=side_lt r.j (mult86 k) 13920 1
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(half2 (mult86 k)).a=mult86 k:=by
    simp only [Plan.a,half2,nop,useHalf89];omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,(by unfold Axis.Good;decide:nop.Good),useHalf_ok (by omega:0<mult86 k),(by unfold Axis.Good;decide:nop.Good),?_,?_,?_⟩
  all_goals simp only [cut,nop,half2,useHalf89,Fin.val_one,Fin.val_zero] <;> omega
private theorem half23_valid {k:ℕ} (r:Shape) (s:Region) (hs:0<k) (ht:k≤766):
    (half23 (mult86 k) s).Valid 0 k (cut r k 1 4) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  obtain ⟨hm,hk⟩:=splitN_ok hl (doubled89 s)
  have hb:=side_lt r.b (mult86 k) 32160 1
  have hj:=side_lt r.j (mult86 k) 13920 4
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(half23 (mult86 k) s).a=mult86 k:=by
    simp only [Plan.a,half23,nop,useHalf89,useN];omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,(by unfold Axis.Good;decide:nop.Good),useHalf_ok hm,useN_ok (by omega:0<mult86 k-splitN (mult86 k) (doubled89 s)),?_,?_,?_⟩
  all_goals simp only [cut,nop,half23,useHalf89,useN,Fin.val_one,Fin.val_zero] <;> omega

private theorem triple_valid {k:ℕ} (r:Shape) (s:Region) (hs:0<k) (ht:k≤766):
    (triple89 (mult86 k) s).Valid 1 k (cut r k 3 5) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  have hp:3≤mult86 k:=by
    have hh:2≤2*K1.p/k:=(Nat.le_div_iff_mul_le hs).mpr (by have : 1532<2*K1.p:=(by decide);omega)
    unfold mult86;omega
  have tr:=triple_ok89 s hp
  have hb:=side_lt r.b (mult86 k) 32160 3
  have hj:=side_lt r.j (mult86 k) 13920 5
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(triple89 (mult86 k) s).a=mult86 k:=by
    simp only [Plan.a,triple89,useN];omega
  unfold Plan.Valid
  rw [he]
  have h1:0<first89 (mult86 k) s:=Nat.succ_pos _
  have h2:0<second89 (mult86 k) s:=Nat.succ_pos _
  have h3:0<mult86 k-first89 (mult86 k) s-second89 (mult86 k) s:=by omega
  refine ⟨ha,min_le_left _ _,useN_ok h1,useN_ok h2,useN_ok h3,?_,?_,?_⟩
  all_goals simp only [cut,triple89,useN,Fin.val_one,Fin.val_zero] <;> omega

def bill (r:Shape) (k:ℕ) (x:Shape):ℕ:=
  let m:=mult86 k
  let z0:=cut r k 0 0
  let z1:=cut r k 0 1
  let z2:=cut r k 1 1
  let z3:=cut r k 1 2
  let z4:=cut r k 1 3
  let z5:=cut r k 1 4
  let z6:=cut r k 2 4
  let z7:=cut r k 2 5
  let z8:=cut r k 3 5
  Jsum (minus z1 x) (z0.j-x.j) (half2 m) +
  Bsum (minus z2 x) (z1.b-x.b) (solo1 m) +
  Jsum (minus z3 x) (z2.j-x.j) (solo2 m) +
  Jsum (minus z4 x) (z3.j-x.j) (solo m) +
  Jsum (minus z5 x) (z4.j-x.j) (half23 m (jp89 (minus z5 x) (z4.j-x.j))) +
  Bsum (minus z6 x) (z5.b-x.b) (pair13 m (bp89 (minus z6 x))) +
  Jsum (minus z7 x) (z6.j-x.j) (pair m (jp89 (minus z7 x) (z6.j-x.j))) +
  Bsum (minus z8 x) (z7.b-x.b) (triple89 m (tp89 (minus z8 x)))

theorem Frame.shell [Module.Finite F V] (g:Frame D k x V)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    (hs:0<k) (ht:k≤766) (hx:InBox x (cut r k 0 0)) :
    Module.finrank F (within V x (cut r k 3 5))≤bill r k x:=by
  have h0:=g.core hht no hs ht hx
  have h1:=g.jstep hht no (l:=0) (in_trans hx (cut_le (by decide:0≤0) (by decide:0≤1))) (half2_valid _ hs ht) rfl
  have h2:=g.bstep hht no (l:=0) (in_trans hx (cut_le (by decide:0≤1) (by decide:0≤1))) (solo1_valid _ hs ht)
  have h3:=g.jstep hht no (l:=1) (in_trans hx (cut_le (by decide:0≤1) (by decide:0≤2))) (solo2_valid _ hs ht) rfl
  have h4:=g.jstep hht no (l:=2) (in_trans hx (cut_le (by decide:0≤1) (by decide:0≤3))) (solo3_valid _ hs ht) rfl
  have h5:=g.jstep hht no (l:=3) (in_trans hx (cut_le (by decide:0≤1) (by decide:0≤4))) (half23_valid _ (jp89 (minus (cut r k 1 4) x) ((cut r k 1 3).j-x.j)) hs ht) rfl
  have h6:=g.bstep hht no (l:=1) (in_trans hx (cut_le (by decide:0≤2) (by decide:0≤4))) (pair13_valid _ (bp89 (minus (cut r k 2 4) x)) hs ht)
  have h7:=g.jstep hht no (l:=4) (in_trans hx (cut_le (by decide:0≤2) (by decide:0≤5))) (pair_ok _ _ (jp89 (minus (cut r k 2 5) x) ((cut r k 2 4).j-x.j)) hs ht (by decide)) rfl
  have h8:=g.bstep hht no (l:=2) (in_trans hx (cut_le (by decide:0≤3) (by decide:0≤5))) (triple_valid _ (tp89 (minus (cut r k 3 5) x)) hs ht)
  rw [h0,zero_add] at h1
  have h2:=h2.trans (Nat.add_le_add_right h1 _)
  have h3:=h3.trans (Nat.add_le_add_right h2 _)
  have h4:=h4.trans (Nat.add_le_add_right h3 _)
  have h5:=h5.trans (Nat.add_le_add_right h4 _)
  have h6:=h6.trans (Nat.add_le_add_right h5 _)
  have h7:=h7.trans (Nat.add_le_add_right h6 _)
  have h8:=h8.trans (Nat.add_le_add_right h7 _)
  exact h8
end
end Koala6979.Part41.Pivot87
