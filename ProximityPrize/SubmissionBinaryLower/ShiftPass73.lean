import ProximityPrize.SubmissionBinaryLower.DropHasse72
import ProximityPrize.SubmissionBinaryLower.ShiftGrid73
import ProximityPrize.SubmissionBinaryLower.ShiftCancel73
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.DE.uxY
open Fq Polynomial ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}(η:BF64 →+* F)
local notation "Hi" => linear η Os
local notation "Lo" => linear η Qm
private lemma wc:(Hi).natDegree=4096:=
 Kt η Os 12 oQ (by decide+kernel)
private lemma wb{c:ℕ}(f:Frame S 512 4096 Hi Lo p)
 (b:max S.e.natDegree p.natDegree<=c):
 GQ S 1 0 c 1/\GQ S 1 0 c Hi:=by
 let h:=Hi
 have d:GQ S 1 0 c (1:F[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans b),?_⟩
  intro R _ _ σ x y nil a j k
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have g:GQ S 1 0 c h:=by
  refine⟨OX S.e*C h-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ b
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil a j k
  rw[f.ej,eval₂_add,eval₂_mul] at a
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  unfold h;rw[f.high R σ x y]
  linear_combination a
 exact⟨d,g⟩
private lemma we{c:ℕ}(f:Frame S 512 4096 Hi Lo p)
 (g:max S.e.natDegree p.natDegree<=c):abG S 1 0 c 0 4096:=by
 obtain⟨a,b⟩:=wb η f g
 have d:=wc η
 exact⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨Hi,by intro e;rw[e,natDegree_zero] at d;omega,d,b⟩⟩
private def wf:uk4.aSI 6 3 Os:=
 ⟨[iU 16521101737638755413,iU 2422357957737611825,iU 2990545450162614354],
  [iU 522772852359635064,iU 14325103950853898170,iU 11365852732186767204],by decide,by decide,by decide+kernel,by decide+kernel⟩
private lemma wa(f:Frame S 512 4096 Hi Lo p){c:ℕ}(a:S.e.natDegree<=c):
 GQ S 1 0 c 1:=by
 refine⟨OX S.e,(aev S.e).trans a,?_⟩
 intro R _ _ σ x y nil b d g
 rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
private lemma hD{T:F[X]}(dt:T.natDegree<=15):(Hi+T).natDegree=4096:=by
 have a:=wc η
 rw[natDegree_add_eq_left_of_natDegree_lt oT,a]
private lemma wd(f:Frame S 512 4096 Hi Lo p){T:F[X]}(dt:T.natDegree<=15)
 {c:ℕ}(l:GQ S 1 0 c 1)(h:GQ S 1 0 c (Hi+T)):abG S 1 0 c 0 4096:=by
 have a:=hD η dt
 exact⟨⟨1,one_ne_zero,natDegree_one,l⟩,
  ⟨Hi+T,by intro u;rw[u,natDegree_zero] at a;omega,a,h⟩⟩
lemma eqV(f:Frame S 512 4096 Hi Lo p){T:F[X]}(dt:T.natDegree<=15)
 {c:ℕ}(l:GQ S 1 0 c 1)(h:GQ S 1 0 c (Hi+T))(o:0<S.e.natDegree)
 (y t:ℕ)(du:S.U.natDegree=y)(v:5120<=y)(u:y<=8192)
 (s:512∣y)(q:512*c+2048<=y)(w:2048<=t):Hit S y t 512:=by
 have a (M n r:ℕ)(high:28735+n*y<(M+1)*r)
   (size:(7*c+64)*r<(n+1)*512)(rp:0<r)(rl:r<=512):Pb S M:=by
  apply iG3 η rfl rfl wf T dt f (hD η dt) o 7 63 c n r M
   oQ oQ l h rp rl _ oT
  rw[du];exact high
 by_cases b:y<=5120
 ·exact⟨1106,a 1106 104 507 oT oT oQ oQ,by omega⟩
 by_cases d:y<=5632
 ·exact⟨1289,a 1289 111 507 oT oT oQ oQ,by omega⟩
 by_cases g:y<=6144
 ·exact⟨1485,a 1485 116 499 oT oT oQ oQ,by omega⟩
 by_cases j:y<=6656
 ·exact⟨1697,a 1697 124 503 oT oT oQ oQ,by omega⟩
 by_cases k:y<=7168
 ·exact⟨1919,a 1919 132 508 oT oT oQ oQ,by omega⟩
 by_cases m:y<=7680
 ·exact⟨2157,a 2157 137 501 oT oT oQ oQ,by omega⟩
 exact⟨2409,a 2409 145 505 oT oT oQ oQ,by omega⟩
def Shape(z y m d:ℤ):Prop:=
 y<=4608\/12032<=y\/1000*m<=899376+194*y-68*z+52*d \/
 (4096<=d/\10752<=y)\/(4096<=d/\10240<=y/\4*z+8192<=y)
lemma pass(f:Frame S 512 4096 Hi Lo p)
 (z y m d:ℤ)(ze:z=128*S.e.natDegree)(ye:y=S.U.natDegree)
 (C:256<=d)(s:512∣S.U.natDegree->512<=d)
 (bound:∀M:ℕ,Pb S M->m<=(M:ℤ))
 (Q:∀k:ℤ,k=512\/k=4096->4*z+k<=y->
   (∀i,512*((Ny i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 Shape z y m d:=by
 have F:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 by_cases G:y<=4608
 ·exact .inl G
 by_cases L:12032<=y
 ·exact .inr (.inl L)
 have l {t r:ℕ}(thy:S.U.natDegree=512*S.e.natDegree+t)
    (rd:(r:ℤ)<=d)(hy:Hit S S.U.natDegree t r):Shape z y m d:=by
  obtain⟨M,ht,H⟩:=hy
  have:=bound M ht
  exact .inr (.inr (.inl oT))
 have h:=we η f (c:=S.U.natDegree/512) oT
 have j {t:ℕ}(ht:S.U.natDegree=512*S.e.natDegree+t):
    abG S 0 512 0 (512*S.e.natDegree) t:=
   (f.ae1 (c:=_) rfl ht le_rfl).2
 by_cases b:S.U.natDegree=512*S.e.natDegree+256
 ·apply l (r:=256) b C
  exact lVQ f.len h (j b) oT oT oT oT oT
 have W:S.U.natDegree=512*p.natDegree:=by omega
 have u:512<=d:=s oT
 have A {t:ℕ}(g:dJL S t)(ht:512*S.e.natDegree+4096+t<=S.U.natDegree \/
   512*S.e.natDegree+4096=S.U.natDegree/\t<=128):4096<=d:=by
  apply Q 4096 (.inr rfl) oT
  intro i
  have:=g i
  omega
 have I {t:ℕ}(hb:S.U.natDegree=512*S.e.natDegree+t)(norm0:¬2048∣t\/t=10240):Shape z y m d:=by
  apply l (r:=512) hb u
  exact iGc f.len h (j hb) oT oT oT oT oT norm0 oT oT
 let T:=S.U.natDegree-512*S.e.natDegree
 have n:S.U.natDegree=512*S.e.natDegree+T:=by unfold T;omega
 by_cases P:¬2048∣T\/T=10240
 ·exact I n P
 have D:T=2048\/T=4096\/T=6144\/T=8192:=by omega
 rcases D with t|t|t|t<;>rw[t] at n
 ·by_cases E:9216<=S.U.natDegree
  ·exact l (r:=512) n u (lVP f.len h (j n) oT oT E oT oT)
  apply l (r:=512) n u
  rcases split η f 0 (.inl rfl) oT with ⟨a,K⟩|⟨q,w,x⟩
  ·have v:=esa η f 0 a K (S.U.natDegree/512) oT
   exact lVM f.len h v oT oT oT oT oT
  have o:=wa η f (c:=S.e.natDegree+0) oT
  by_cases B:8704<=S.U.natDegree
  ·exact izt f.len (wd η f w o x) (j n) oT oT B oT oT
  exact eqV η f w o x oT _ _ rfl oT oT oT oT oT
 ·rcases split η f 4 (.inr (.inl rfl)) oT with ⟨a,K⟩|⟨q,w,x⟩
  ·have v:=esa η f 1 a K (S.U.natDegree/512) oT
   exact l (r:=512) n u (lVN f.len h v oT oT oT oT oT)
  have o:=wa η f (c:=S.e.natDegree+4) oT
  by_cases B:S.U.natDegree<=8192
  ·exact l (r:=512) n u (eqV η f w o x oT _ _ rfl oT B oT oT oT)
  have R:=wd η f w o x
  obtain⟨v,vl,vh,vs,va,vg⟩:=single η f w o x n
  by_cases V:v=128
  ·subst v
   have H:=A vg (.inr ⟨n.symm,le_rfl⟩)
   by_cases O:10752<=y
   ·exact .inr (.inr (.inr (.inl ⟨H,O⟩)))
   exact l (r:=4096) n H (lWO f.len R va oT oT oT oT oT)
  exact l (r:=512) n u (lWP f.len R va oT oT oT oT oT oT)
 ·apply l (r:=512) n u
  by_cases N:S.U.natDegree=6144\/8704<=S.U.natDegree
  ·exact lWN f.len h (j n) oT oT oT oT oT N
  rcases split η f 8 (.inr (.inr rfl)) oT with ⟨a,K⟩|⟨q,w,x⟩
  ·have v:=esa η f 2 a K (S.U.natDegree/512) oT
   exact lVO f.len h v oT oT oT oT oT
  exact eqV η f w (wa η f oT) x oT _ _ rfl oT oT oT oT oT
 ·obtain⟨a0,a1⟩:=wb η f (c:=S.U.natDegree/512) oT
  obtain⟨v,vl,vh,vn,vs,va,vg⟩:=aSv η f a0 a1 n
  by_cases V:v<4096
  ·have H:=A vg (.inl oT)
   by_cases O:10240<=y
   ·exact .inr (.inr (.inr (.inr ⟨H,O,by omega⟩)))
   exact l (r:=4096) n H (lVK f.len h va oT oT oT oT oT ⟨vl,V,vs⟩)
  exact l (r:=512) n u (lVL f.len h va oT oT oT oT oT oT)
