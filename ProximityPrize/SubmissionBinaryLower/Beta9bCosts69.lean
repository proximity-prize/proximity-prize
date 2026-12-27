import ProximityPrize.SubmissionBinaryLower.DropHasse72
import ProximityPrize.SubmissionBinaryLower.EdgeRefund14x72
import ProximityPrize.SubmissionBinaryLower.StableE3263
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Shift73
open B6444Field Polynomial B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => linear η high7
local notation "Lo" => linear η low7
private theorem highD : (Hi).natDegree=4096:=
 linear_degree η high7 12 (by decide) (by decide +kernel)
private theorem highPack {c:ℕ} (f:Frame S 512 4096 Hi Lo p)
 (cc:max S.e.natDegree p.natDegree≤c):
 Packed S 1 0 c 1 ∧ Packed S 1 0 c Hi:=by
 let h:=Hi
 have e0:Packed S 1 0 c (1:F[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  unfold h;rw[f.high R σ x y]
  linear_combination hJ
 exact ⟨e0,e1⟩
private theorem axisHi {c:ℕ} (f:Frame S 512 4096 Hi Lo p)
 (cc:max S.e.natDegree p.natDegree≤c):Axis S 1 0 c 0 4096:=by
 obtain ⟨a,b⟩:=highPack η f cc
 have d:=highD η
 exact ⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨Hi,by intro e;rw[e,natDegree_zero] at d;omega,d,b⟩⟩
private def cert73_69:Pole53.Certificate 6 3 high7:=
 ⟨[elt 16521101737638755413,elt 2422357957737611825,elt 2990545450162614354],
  [elt 522772852359635064,elt 14325103950853898170,elt 11365852732186767204],by decide,by decide,by decide +kernel,by decide +kernel⟩
private theorem onePack (f:Frame S 512 4096 Hi Lo p) {c:ℕ} (cc:S.e.natDegree≤c):
 Packed S 1 0 c 1:=by
 refine ⟨here S.e,(here_deg S.e).trans cc,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]

private theorem hD {T:F[X]} (dt:T.natDegree≤15):(Hi+T).natDegree=4096:=by
 have hd:=highD η
 rw[natDegree_add_eq_left_of_natDegree_lt (by omega),hd]

private theorem axT (f:Frame S 512 4096 Hi Lo p) {T:F[X]} (dt:T.natDegree≤15)
 {c:ℕ} (l:Packed S 1 0 c 1) (h:Packed S 1 0 c (Hi+T)):Axis S 1 0 c 0 4096:=by
 have hd:=hD η dt
 exact ⟨⟨1,one_ne_zero,natDegree_one,l⟩,
  ⟨Hi+T,by intro u;rw[u,natDegree_zero] at hd;omega,hd,h⟩⟩

theorem narrowCut (f:Frame S 512 4096 Hi Lo p) {T:F[X]} (dt:T.natDegree≤15)
 {c:ℕ} (l:Packed S 1 0 c 1) (h:Packed S 1 0 c (Hi+T)) (ep:0<S.e.natDegree)
 (y t:ℕ) (du:S.U.natDegree=y) (lo:5120≤y) (hi:y≤8192)
 (dv:512∣y) (cy:512*c+2048≤y) (lt:2048≤t):Hit S y t 512:=by
 have go (M n r:ℕ) (high:28735+n*y<(M+1)*r)
    (size:(7*c+64)*r<(n+1)*512) (rp:0<r) (rl:r≤512):Cut S M:=by
  apply offsetCut η rfl rfl cert73_69 T dt f (hD η dt) ep 7 63 c n r M
    (by decide) (by decide) l h rp rl _ (by omega)
  rw[du];exact high
 by_cases c5120:y≤5120
 ·exact ⟨1106,go 1106 104 507 (by omega) (by omega) (by decide) (by decide),by omega⟩
 by_cases c5632:y≤5632
 ·exact ⟨1289,go 1289 111 507 (by omega) (by omega) (by decide) (by decide),by omega⟩
 by_cases c6144:y≤6144
 ·exact ⟨1485,go 1485 116 499 (by omega) (by omega) (by decide) (by decide),by omega⟩
 by_cases c6656:y≤6656
 ·exact ⟨1697,go 1697 124 503 (by omega) (by omega) (by decide) (by decide),by omega⟩
 by_cases c7168:y≤7168
 ·exact ⟨1919,go 1919 132 508 (by omega) (by omega) (by decide) (by decide),by omega⟩
 by_cases c7680:y≤7680
 ·exact ⟨2157,go 2157 137 501 (by omega) (by omega) (by decide) (by decide),by omega⟩
 exact ⟨2409,go 2409 145 505 (by omega) (by omega) (by decide) (by decide),by omega⟩
def Shape (z y m d:ℤ):Prop:=
 y≤4608 ∨ 12032≤y ∨ 1000*m≤899376+194*y-68*z+52*d ∨
 (4096≤d ∧ 10752≤y) ∨ (4096≤d ∧ 10240≤y ∧ 4*z+8192≤y)
theorem pass (f:Frame S 512 4096 Hi Lo p)
 (z y m d:ℤ) (ze:z=128*S.e.natDegree) (ye:y=S.U.natDegree)
 (early:256≤d) (premium:512∣S.U.natDegree→512≤d)
 (bound:∀M:ℕ,Cut S M→m≤(M:ℤ))
 (reb:∀k:ℤ,k=512∨k=4096→4*z+k≤y→
   (∀i,512*((hasseD i S.J S.e).natDegree:ℤ)≤8*z+(y-4*z-k))→k≤d):
 Shape z y m d:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 by_cases small:y≤4608
 ·exact .inl small
 by_cases tall:12032≤y
 ·exact .inr (.inl tall)
 have hit {t r:ℕ} (thy:S.U.natDegree=512*S.e.natDegree+t)
    (rd:(r:ℤ)≤d) (hy:Hit S S.U.natDegree t r):Shape z y m d:=by
  obtain ⟨M,ht,hm⟩:=hy
  have:=bound M ht
  exact .inr (.inr (.inl (by omega)))
 have norm:=axisHi η f (c:=S.U.natDegree/512) (by omega)
 have axes0 {t:ℕ} (ht:S.U.natDegree=512*S.e.natDegree+t):
    Axis S 0 512 0 (512*S.e.natDegree) t:=
   (f.axes (c:=_) rfl ht le_rfl).2
 by_cases b:S.U.natDegree=512*S.e.natDegree+256
 ·apply hit (r:=256) b early
  exact gridplain256 f.len norm (axes0 b) (by omega) (by omega) (by omega) (by omega) (by omega)
 have dp:S.U.natDegree=512*p.natDegree:=by omega
 have cd:512≤d:=premium (by omega)
 have more {t:ℕ} (g:Grant S t) (ht:512*S.e.natDegree+4096+t≤S.U.natDegree ∨
   512*S.e.natDegree+4096=S.U.natDegree∧t≤128):4096≤d:=by
  apply reb 4096 (.inr rfl) (by omega)
  intro i
  have:=g i
  omega
 have base {t:ℕ} (hb:S.U.natDegree=512*S.e.natDegree+t) (norm0:¬2048∣t∨t=10240):Shape z y m d:=by
  apply hit (r:=512) hb cd
  exact gridplain f.len norm (axes0 hb) (by omega) (by omega) (by omega) (by omega) (by omega) norm0 (by omega) (by omega)
 let T:=S.U.natDegree-512*S.e.natDegree
 have bt:S.U.natDegree=512*S.e.natDegree+T:=by unfold T;omega
 by_cases nor:¬2048∣T∨T=10240
 ·exact base bt nor
 have kinds:T=2048 ∨ T=4096 ∨ T=6144 ∨ T=8192:=by omega
 rcases kinds with t|t|t|t <;> rw[t] at bt
 ·by_cases large:9216≤S.U.natDegree
  ·exact hit (r:=512) bt cd (gridplain2048 f.len norm (axes0 bt) (by omega) (by omega) large (by omega) (by omega))
  apply hit (r:=512) bt cd
  rcases split η f 0 (.inl rfl) (by omega) with ⟨a,hh⟩|⟨q,dq,hq⟩
  ·have v:=edgeAxis η f 0 a hh (S.U.natDegree/512) (by omega)
   exact gridedge2048 f.len norm v (by omega) (by omega) (by omega) (by omega) (by omega)
  have one:=onePack η f (c:=S.e.natDegree+0) (by omega)
  by_cases big:8704≤S.U.natDegree
  ·exact gridadjust f.len (axT η f dq one hq) (axes0 bt) (by omega) (by omega) big (by omega) (by omega)
  exact narrowCut η f dq one hq (by omega) _ _ rfl (by omega) (by omega) (by omega) (by omega) (by omega)
 ·rcases split η f 4 (.inr (.inl rfl)) (by omega) with ⟨a,hh⟩|⟨q,dq,hq⟩
  ·have v:=edgeAxis η f 1 a hh (S.U.natDegree/512) (by omega)
   exact hit (r:=512) bt cd (gridedge4096 f.len norm v (by omega) (by omega) (by omega) (by omega) (by omega))
  have one:=onePack η f (c:=S.e.natDegree+4) (by omega)
  by_cases big:S.U.natDegree≤8192
  ·exact hit (r:=512) bt cd (narrowCut η f dq one hq (by omega) _ _ rfl (by omega) big (by omega) (by omega) (by omega))
  have ax:=axT η f dq one hq
  obtain ⟨v,vl,vh,vs,va,vg⟩:=single η f dq one hq bt
  by_cases sm:v=128
  ·subst v
   have hm:=more vg (.inr ⟨bt.symm,le_rfl⟩)
   by_cases lt:10752≤y
   ·exact .inr (.inr (.inr (.inl ⟨hm,lt⟩)))
   exact hit (r:=4096) bt hm (gridsingle4096 f.len ax va (by omega) (by omega) (by omega) (by omega) (by omega))
  exact hit (r:=512) bt cd (gridsingle512 f.len ax va (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
 ·apply hit (r:=512) bt cd
  by_cases wide:S.U.natDegree=6144∨8704≤S.U.natDegree
  ·exact gridplain6144 f.len norm (axes0 bt) (by omega) (by omega) (by omega) (by omega) (by omega) wide
  rcases split η f 8 (.inr (.inr rfl)) (by omega) with ⟨a,hh⟩|⟨q,dq,hq⟩
  ·have v:=edgeAxis η f 2 a hh (S.U.natDegree/512) (by omega)
   exact gridedge6144 f.len norm v (by omega) (by omega) (by omega) (by omega) (by omega)
  exact narrowCut η f dq (onePack η f (by omega)) hq (by omega) _ _ rfl (by omega) (by omega) (by omega) (by omega) (by omega)
 ·obtain ⟨a0,a1⟩:=highPack η f (c:=S.U.natDegree/512) (by omega)
  obtain ⟨v,vl,vh,vn,vs,va,vg⟩:=double η f a0 a1 bt
  by_cases sm:v<4096
  ·have hm:=more vg (.inl (by omega))
   by_cases lt:10240≤y
   ·exact .inr (.inr (.inr (.inr ⟨hm,lt,by omega⟩)))
   exact hit (r:=4096) bt hm (griddouble4096 f.len norm va (by omega) (by omega) (by omega) (by omega) (by omega) ⟨vl,sm,vs⟩)
  exact hit (r:=512) bt cd (griddouble512 f.len norm va (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
