import ProximityPrize.SubmissionLower.Tag87
import ProximityPrize.SubmissionLower.Bound86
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

def spare:ℕ:=K1.p-32160
def nop:Axis:=⟨0,0,1⟩
def useN (a:ℕ):Axis:=⟨a,spare,(spare-1)/a+1⟩

def splitN (a:ℕ) (g:Region):ℕ:=(a-2)*g.c/(g.b+g.c)+1
def pair (a:ℕ) (g:Region):Plan:=
  let m:=splitN a g
  ⟨nop,useN m,useN (a-m)⟩
def solo (a:ℕ):Plan:=⟨nop,nop,useN a⟩
def oneBill (a:ℕ) (s:Region):ℕ:=
  s.len*s.a*s.b*((spare-1)/a+1)
def twoBill (a:ℕ) (s:Region):ℕ:=
  let m:=splitN a s
  Nat.max (s.len*s.a*((spare-1)/m+1)*s.c) (s.len*s.a*s.b*((spare-1)/(a-m)+1))

theorem useN_ok {a:ℕ} (h:0<a):(useN a).Good:=by
  refine ⟨Nat.succ_pos _,?_,by change spare+32160 ≤ K1.p;decide⟩
  change spare ≤ a*((spare-1)/a+1)
  have :=Nat.mod_add_div (spare-1) a
  have :=Nat.mod_lt (spare-1) h
  rw [Nat.mul_add,mul_one]
  omega

theorem splitN_ok {a:ℕ} (h:2≤a) (s:Region):0<splitN a s ∧ splitN a s<a:=by
  have hdiv:(a-2)*s.c/(s.b+s.c)≤a-2:=by
    by_cases hz:s.b+s.c=0
    · simp [hz]
    exact (Nat.div_le_div_right (Nat.mul_le_mul_left (a-2) (Nat.le_add_left s.c s.b)) : _ ≤
      (a-2)*(s.b+s.c)/(s.b+s.c)).trans (by rw [Nat.mul_div_cancel _ (by omega:0<s.b+s.c)])
  refine ⟨Nat.succ_pos _,?_⟩
  unfold splitN
  omega

theorem solo_score (a:ℕ) (s:Region):s.score (solo a)=oneBill a s:=by
  simp [Region.score,solo,Axis.width,nop,useN,oneBill,show spare≠0 by decide]
theorem pair_score (a:ℕ) (s:Region):s.score (pair a s)=twoBill a s:=by
  simp [Region.score,pair,Axis.width,nop,useN,twoBill,show spare≠0 by decide]

def sliceDim (x a n t:ℕ):ℕ:=min n (((x+1)*K1.p+t*spare-1)/a)
def cut (r:Shape) (k b j:ℕ):Shape:=
  let a:=mult86 k
  ⟨sliceDim r.b a 32160 b,sliceDim r.j a 13920 j,sliceDim r.t a 4320 0⟩

theorem side_le (x a n t u:ℕ) (h:t≤u):sliceDim x a n t≤sliceDim x a n u:=
  min_le_min le_rfl (Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right spare h) _) _))

theorem cut_le {r:Shape} {k b j m n:ℕ} (h:b≤m) (g:j≤n):
    InBox (cut r k b j) (cut r k m n):=⟨side_le _ _ _ _ _ h,side_le _ _ _ _ _ g,le_rfl⟩

theorem cut_zero (r:Shape) (k:ℕ):cut r k 0 0=box86 r k:=by
  simp [cut,sliceDim,box86,side86]

theorem cut_bank (r:Shape) (k b j:ℕ):InBox (cut r k b j) bank:=
  ⟨min_le_left _ _,min_le_left _ _,min_le_left _ _⟩

theorem side_lt (x a n t:ℕ):a*sliceDim x a n t<K1.p*(x+1)+t*spare:=by
  have hp:0<K1.p:=by decide
  have hpos:0<(x+1)*K1.p:=Nat.mul_pos (Nat.succ_pos _) hp
  have h:a*sliceDim x a n t ≤ (x+1)*K1.p+t*spare-1:=by
    apply (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  rw [mul_comm K1.p]
  omega

theorem mult_ok {k:ℕ} (hs:0<k) (ht:k≤766):2≤mult86 k ∧ 2*K1.p≤k*mult86 k:=by
  have hs':=Nat.mod_lt (2*K1.p) hs
  have hm:=Nat.mod_add_div (2*K1.p) k
  unfold mult86
  rw [Nat.mul_add,mul_one]
  have hlt : 766<2*K1.p := by decide
  have hq : 1≤2*K1.p/k:=(Nat.le_div_iff_mul_le hs).mpr (by rw [one_mul];omega)
  omega

theorem solo_ok {k:ℕ} (r:Shape) (hs:0<k) (ht:k≤766):
    (solo (mult86 k)).Valid 0 k (cut r k 0 3) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  have hb:=side_lt r.b (mult86 k) 32160 0
  have hj:=side_lt r.j (mult86 k) 13920 3
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(solo (mult86 k)).a=mult86 k:=by simp [Plan.a,solo,nop,useN]
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,(by unfold Axis.Good;decide:nop.Good),(by unfold Axis.Good;decide:nop.Good),useN_ok (by omega:0<mult86 k),?_,?_,?_⟩
  · simp only [cut,nop,solo,useN];omega
  · simpa only [cut,nop,solo,useN,Nat.mul_zero,add_zero,zero_add] using hj
  · simp only [cut,nop,solo,useN];omega

theorem pair_ok {k b:ℕ} (r:Shape) (i:Fin 4) (s:Region) (hs:0<k) (ht:k≤766) (hb:b≤2):
    (pair (mult86 k) s).Valid i k (cut r k b 5) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  obtain ⟨hm,hk⟩:=splitN_ok hl s
  have hB:=side_lt r.b (mult86 k) 32160 b
  have hj:=side_lt r.j (mult86 k) 13920 5
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(pair (mult86 k) s).a=mult86 k:=by
    simp only [Plan.a,pair,nop,useN,zero_add]
    omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,(by unfold Axis.Good;decide:nop.Good),useN_ok hm,
    useN_ok (by omega:0<mult86 k-splitN (mult86 k) s),?_,?_,?_⟩
  · have :=Nat.mul_le_mul_right spare hb
    simp only [cut,nop,pair,useN]
    omega
  · simp only [cut,nop,pair,useN,Nat.mul_zero];omega
  · simp only [cut,nop,pair,useN];omega

end
end Koala6979.Part41.Pivot87
