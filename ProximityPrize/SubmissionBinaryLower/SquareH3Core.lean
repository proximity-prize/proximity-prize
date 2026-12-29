import ProximityPrize.SubmissionBinaryLower.FlatPivot70
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.LowRidge74
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.SquareH3
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
namespace HCert
abbrev Row:=Int × List Int
abbrev Rows:=List Row
abbrev Groups:=List (List Rows)
def dot:List Int->List Int->Int
 | a::r,x::v => a*x+dot r v
 | _,_ => 0
def axpy (n:Int):List Int->List Int->List Int
 | a::s,b::r => (a*n+b)::axpy n s r
 | [],r => r
 | a::s,[] => (a*n)::axpy n s []
def mx (n:Int) (u v:Row):Row:=(u.1*n+v.1,axpy n u.2 v.2)
def R0:Row:=(0,[])
def ev (x:List Int) (r:Row):=r.1+dot r.2 x
def holds (x:List Int) (rs:Rows):=∀r∈rs,0≤ev x r
def good (x:List Int) (g:Groups):=∀u∈g,∃r∈u,holds x r
abbrev Comb:=List (Nat × Nat)
def sumw (rs:Rows):Comb->Row
 | [] => R0
 | (j,n)::w => mx n (rs[j]?.getD R0) (sumw rs w)
def neg (a:Row):=mx (-1) a (-1,[])
def legal (s:Row) (k:Nat) (u:Row):Bool:=
 let v:=mx (k:Int) u R0
 decide (v.2=s.2/\s.1<v.1+k)
inductive Tree where
 | done (w:Comb)
 | cut (w:Comb) (k:Nat) (u:Row) (t:Tree)
 | split (u:Row) (l r:Tree)
 | fork (index:Nat) (ls:List Tree)
def zeroes (s:Row):=decide (s.1<0) && s.2.all (· == 0)
def check (gs:Groups):Nat->Rows->Tree->Bool
 | 0,_,_ => false
 | _+1,r,.done w => zeroes (sumw r w)
 | n+1,r,.cut w k u t => legal (sumw r w) k u && check gs n (u::r) t
 | n+1,r,.split u a b => check gs n (u::r) a && check gs n (neg u::r) b
 | n+1,r,.fork j ls =>
  let us:=gs[j]?.getD [ [] ]
  decide (us.length=ls.length) && (us.zip ls).all fun p=>check gs n (p.1++r) p.2
theorem dotadd (k:Int) (u v x:List Int) :
 dot (axpy k u v) x=dot u x*k+dot v x:=by
 induction u generalizing x v with
 | nil =>simp[dot,axpy]
 | cons a r ih =>
  cases x with
  | nil =>simp[dot]
  | cons x t =>
   cases v <;> simp only [axpy,dot,ih,Int.add_mul,Int.mul_right_comm a k x] <;> omega
theorem evalmx (n:Int) (u v:Row) (x:List Int) :
 ev x (mx n u v)=ev x u*n+ev x v:=by
 simp only [ev,mx,dotadd,Int.add_mul]
 omega
theorem zero (x:List Int):ev x R0=0:=by simp [ev,R0,dot]
theorem weight {x:List Int} {r:Rows} (hr:holds x r) (w:Comb):0<=ev x (sumw r w):=by
 induction w with
 | nil=>simp [sumw,zero]
 | cons a w ih =>
  obtain ⟨j,n⟩:=a
  rw [sumw,evalmx]
  have ok:0<=ev x (r[j]?.getD R0):=by
   cases he:r[j]? with
   | none=>simp[zero]
   | some v=>exact hr v (List.mem_of_getElem? he)
  exact Int.add_nonneg (Int.mul_nonneg ok (Int.ofNat_nonneg _)) ih
theorem zeroDot (x v:List Int) (hv:v.all (· == 0)=true):dot v x=0:=by
 induction v generalizing x with
 | nil =>rfl
 | cons a t ih =>
  simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hv
  cases x <;> simp [hv.1,dot,ih _ hv.2]
theorem sound (gs:Groups) (x:List Int) (hg:good x gs) (n:Nat) (rs:Rows) (t:Tree)
 (h:check gs n rs t=true) (hr:holds x rs):False:=by
 induction n generalizing rs t with
 | zero=>simp [check] at h
 | succ n ih =>
  cases t with
  | done w =>
   simp only [check,zeroes,Bool.and_eq_true,decide_eq_true_eq] at h
   have p:=weight hr w
   unfold ev at p
   rw [zeroDot _ _ h.2] at p
   omega
  | cut w k u t =>
   simp only [check,Bool.and_eq_true,legal,decide_eq_true_eq] at h
   have p:=weight hr w
   have d:=evalmx (k:Int) u R0 x
   rw [zero] at d
   have hu:0<=ev x u:=by
    by_cases hh:0<=ev x u
    ·exact hh
    have e:=Int.mul_le_mul_of_nonneg_right (show ev x u<=-1 by omega) (Int.ofNat_nonneg k)
    unfold ev at p d
    rw [h.1.1] at d
    simp only [Int.neg_mul,Int.one_mul] at e
    unfold ev at e
    omega
   apply ih (u::rs) t h.2
   simpa [holds] using And.intro hu hr
  | split u a b =>
   simp only [check,Bool.and_eq_true] at h
   by_cases hu:0<=ev x u
   ·apply ih (u::rs) a h.1
    simpa [holds] using And.intro hu hr
   ·apply ih (neg u::rs) b h.2
    have hv:0<=ev x (neg u):=by
     rw[neg,evalmx]
     have ee:ev x (-1,[])=-1:=by simp [ev,dot]
     rw [ee];omega
    simpa [holds] using And.intro hv hr
  | fork j ls =>
   simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
   have has:∃u∈(gs[j]?.getD [[]]),holds x u:=by
    cases he:gs[j]? with
    | none=>exact ⟨[],by simp,by simp [holds]⟩
    | some g=>exact hg g (List.mem_of_getElem? he)
   obtain ⟨u,hu,ok⟩:=has
   obtain ⟨i,hi,eq⟩:=List.getElem_of_mem hu
   have li:i<ls.length:=h.1 ▸ hi
   have mem:(u,ls[i])∈(gs[j]?.getD [[]]).zip ls:=by
    apply List.mem_iff_getElem.mpr
    refine ⟨i,by rw[List.length_zip];omega,?_⟩
    rw [List.getElem_zip,eq]
   apply ih (u++rs) ls[i] (h.2 _ mem)
   intro a ha
   exact (List.mem_append.mp ha).elim (ok a) (hr a)
def weights:Nat->Nat->Comb
 | 0,_ => []
 | n+1,x => if x=0 then [] else
  let b:=if x%256<128 then 128 else 16384
  (x%128,x/256%b)::weights n (x/256/b)
def digits (b:Nat):Nat->Nat->List Int
 | 0,_ => []
 | n+1,x => (((x%b:Nat):Int)-(b/2:Nat))::digits b n (x/b)
def normal (b x:Nat):Row:=(((x%b:Nat):Int)-(b/2:Nat),digits b 16 (x/b))
def d (w:Nat):=Tree.done (weights 24 w)
def c (w k b x:Nat):=Tree.cut (weights 24 w) k (normal b x)
def s (b x:Nat):=Tree.split (normal b x)
def f:=Tree.fork
end HCert
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
namespace PlaceWP
def tri (x y z:Int):Prop:=
 (x=y/\x<=z)\/(x=z/\x<=y)\/(y=z/\z<=x)
theorem siteWP (a o k p v r q l i j f M:Int)
 (mf:M=max (-a-2*r) 0)
 (io:0<=i) (ll:l<=1) (qo:0<=q) (oe:o%2=0) (qe:q%2=0) (kl:4*j-2*l<=k) (aq:a-f<=2*q) (mq:M<=1+q) (oo:0<=o) (ke:k%2=0) (il:i<=l) (j0:0<=j) (jl:j+l<=1) (a0:0<=a) (a2:a<=2*o+2)
 (fa:f=a%2) (ve:v%2=0) (pL:4*j-3*l<=p)
 (ma:2*M<=a-f+2*l) (mv:4*j-4*l<=v+M)
 (c1:i=1/\a=1/\v=-4->0<=r)
 (c2:i=1/\a+2*r< -1->a+2*r-2<=v)
 (t1:tri (o+2*r) (q+2*(p-k)) (v-k))
 (t2:tri k (2*a+4*r) (q+v-k))
 (km:2*M<=k+4) (par:(p+r)%2=0) :
 0<=28619820*(a-f)+79080969*p+22895856*(v+r)+677843150*l-371912675*i-407907300*j:=by
 unfold tri at t1 t2
 have par2:f=0\/f=1:=by omega
 have types:(l=0/\i=0/\j=0)\/(l=0/\i=0/\j=1)\/(l=1/\i=0/\j=0)\/(l=1/\i=1/\j=0):=by omega
 rcases types with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> rcases par2 with rfl|rfl <;> omega
end PlaceWP
set_option maxHeartbeats 1500000
namespace HRoots
variable {E:Type} [Field E] [CharP E 2]
theorem injectSq {x y:E} (e:x^2=y^2):x=y:=by
 have z:(x+y)^2=0:=by rw[add_pow_char _ _ 2,e,CharTwo.add_self_eq_zero]
 have m:x+y=0:=eq_zero_of_pow_eq_zero z
 exact (add_right_cancel (m.trans (CharTwo.add_self_eq_zero y).symm))
theorem squares (o g a k u Q R T yH zH α χ c:E) (on:o≠0) (tn:T≠0)
 (key:Q*u=k+g^2*a^2*R^4) (rel:u=o*R^2+Q*T^2) (cs:c^2=k)
 (yy:yH^4=Q/o) (zz:zH^4=R/T) (aa:α^2=g*a*T/o) (xx:χ^2=c/(T*o)):
 χ=α*zH^4+yH*(yH+zH^2):=by
 have j:k=g^2*a^2*R^4+Q*u:=by rw[key,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 apply injectSq;apply injectSq
 rw[xx,div_pow,cs,j,rel]
 have frob (a b:E):(a+b)^4=a^4+b^4:=by
  rw [show (4:ℕ)=2^2 by decide,add_pow_char_pow _ _ 2 2]
 rw [<-pow_mul,show (2*2:ℕ)=4 by decide,frob,mul_pow α,mul_pow yH,frob]
 rw [show α^4=(α^2)^2 by ring,aa,show (zH^2)^4=(zH^4)^2 by ring,zz,yy]
 field_simp
 ring
variable (δ:E→E) (sumD:∀a b,δ (a+b)=δ a+δ b) (mulD:∀a b,δ (a*b)=δ a*b+a*δ b)
include mulD in
theorem dsq (x:E):δ (x^2)=0:=by
 rw[pow_two,mulD,mul_comm (δ x),CharTwo.add_self_eq_zero]
include sumD mulD in
theorem chain (yH zH α χ:E) (v:χ=α*zH^4+yH*(yH+zH^2)):
 δ χ=δ α*zH^4+δ yH*zH^2:=by
 rw[v,show yH*(yH+zH^2)=yH^2+yH*zH^2 by ring,sumD,sumD,mulD,mulD,dsq δ mulD,dsq δ mulD,
  show zH^4=(zH^2)^2 by ring,dsq δ mulD]
 ring
include sumD mulD in
theorem live (dd hh mm rr:E) (nz:dd≠0) (flat:δ mm=0)
 (am:hh=1/dd+mm*dd+rr*dd):
 hh*δ dd=(δ hh+δ rr*dd)*dd:=by
 have ident:hh*dd=1+(mm+rr)*dd^2:=by rw[am];field_simp;ring
 have one:δ 1=0:=by simpa using dsq δ mulD (1:E)
 have j:=congrArg δ ident
 rw [mulD,sumD,one,mulD,sumD,flat,dsq δ mulD] at j
 linear_combination j-(δ hh*dd)*CharTwo.two_eq_zero (R:=E)
include sumD mulD in
theorem ddFlat (dd hh mm rr xx:E) (dn:dd≠0) (hn:hh=1/dd+mm*dd+rr*dd)
 (mf:δ mm=0) (df:δ dd=0) (cross:rr*xx=mm*dd):
 δ hh=δ rr*dd/\δ xx*rr=δ rr*xx:=by
 have e:=live δ sumD mulD dd hh mm rr dn mf hn
 rw[df,mul_zero] at e
 have h:δ hh+δ rr*dd=0:=(mul_eq_zero.mp e.symm).resolve_right dn
 have t:=congrArg δ cross
 rw[mulD,mulD,mf,df,zero_mul,mul_zero,zero_add] at t
 constructor
 ·exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero _).symm)
 ·rw[mul_comm];exact add_left_cancel (t.trans (CharTwo.add_self_eq_zero _).symm)
end HRoots
namespace Bridge0
theorem exC {α:Type} (z:α) (zs:List α) (p:α->Prop) :
 (∃u∈z::zs,p u) ↔ p z\/(∃u∈zs,p u):=by simp [List.mem_cons,or_and_right,exists_or]
theorem exN {α:Type} (p:α->Prop):(∃x∈([]:List α),p x) ↔ False:=by simp
theorem emptyH {α:Type} (p:α->Prop):(∀x∈([]:List α),p x) ↔ True:=by simp
def Tri (x y z:Int):Prop:=(x=y/\x<=z)\/(x=z/\x<=y)\/(y=z/\y<=x)
end Bridge0
end ProximityPrize.SubmissionBinaryLower.SquareH3
end
