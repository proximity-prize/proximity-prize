import ProximityPrize.SubmissionBinaryLower.Layer74
import ProximityPrize.SubmissionBinaryLower.ProbeClaim72
import ProximityPrize.SubmissionBinaryLower.ShiftPass73
import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.AuxBill70
import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
import ProximityPrize.SubmissionBinaryLower.SKApply60
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw ufC
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem halfTop79 (hd:h.natDegree=4096) (sp:Sparse h) (b:F):
 ∃ z:F,(C z*h+C b*Polynomial.X^4096).natDegree<=2048:=by
 have hn:h≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
 have nt:h.coeff 4096≠0:=by rw[<-hd];exact leadingCoeff_ne_zero.mpr hn
 let z:=-b/h.coeff 4096
 refine⟨z,?_⟩
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow]
 split
 ·next eq=>rw[eq,mul_one,show z= -b/h.coeff 4096 from rfl,div_mul_cancel₀ _ nt,neg_add_cancel]
 next ne=>
  have hh:h.coeff i=0:=by
   by_contra bad
   obtain⟨j,rfl⟩:=sp i (by omega) bad
   by_cases sm:j<=11
   ·have:=Nat.pow_le_pow_right (by decide:0<2) sm;norm_num at this;omega
   have m:2^12<=(2:ℕ)^j:=Nat.pow_le_pow_right (by decide) (by omega)
   norm_num at m
   exact bad (coeff_eq_zero_of_natDegree_lt (by omega))
  rw[hh,mul_zero,mul_zero,add_zero]
theorem shiftAxis79 {a:F} {s b:ℕ} (f:Frame S 512 4096 h l p)
 (hd:h.natDegree=4096) (sp:Sparse h) (ld:l.natDegree=256)
 (eq:s*(512*2^b)=4096) (low:b=0\/b=1) (c r:ℕ)
 (cc:max S.e.natDegree p.natDegree<=c)
 (tail:(p+C a*(Polynomial.X^s*S.e)).natDegree=S.e.natDegree+r)
 (large:2048<512*2^b*r):
 Axis S 1 (2^b*512) c (512*2^b*S.e.natDegree) (512*2^b*r):=by
 let v:=S.e^512
 let t:=512*2^b
 let q:=p+C a*(Polynomial.X^s*S.e)
 obtain⟨z,dz⟩:=halfTop79 hd sp (a^t)
 let g:=C z*(h*v^(2^b))+S.U^(2^b)
 have xp:(C a*(Polynomial.X^s*S.e))^t=C (a^t)*Polynomial.X^4096*v^(2^b):=by
  unfold v
  rw[mul_pow,mul_pow,map_pow,<-pow_mul,<-pow_mul,show s*t=4096 from eq,mul_assoc]
 have qp:q^t=p^t+C (a^t)*Polynomial.X^4096*v^(2^b):=by
  have tt:t=2^(9+b):=by rw[pow_add];rfl
  rw[<-xp,tt]
  exact add_pow_char_pow _ _ 2 _
 have up:S.U^(2^b)=l^(2^b)*v^(2^b)+p^t:=by
  rw[f.eu,f.len,add_pow_char_pow _ _ 2,mul_pow,<-pow_mul p]
 have gg:g=(C z*h+C (a^t)*Polynomial.X^4096+l^(2^b))*v^(2^b)+q^t:=by
  unfold g
  rw[up,qp,add_mul,add_mul]
  have zz:=CharTwo.add_self_eq_zero (C (a^t)*Polynomial.X^4096*v^(2^b))
  linear_combination -zz
 have gd:g.natDegree=t*S.e.natDegree+t*r:=by
  rw[gg,natDegree_add_eq_right_of_natDegree_lt]
  ·rw[natDegree_pow,show q.natDegree=S.e.natDegree+r from tail,mul_add]
  have ld':(l^(2^b)).natDegree<=2048:=by rw[natDegree_pow,ld];rcases low with rfl|rfl<;>decide
  apply lt_of_le_of_lt (natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_add_le _ _).trans (max_le dz ld')) le_rfl))
  unfold v
  rw[natDegree_pow,natDegree_pow,natDegree_pow,show q.natDegree=S.e.natDegree+r from tail,mul_add]
  unfold t
  rw[<-mul_assoc,mul_comm (2^b) 512]
  omega
 obtain⟨p1,ph⟩:=f.u4e hd (by decide) c cc
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 rw[f.len] at pu pv
 have w0:Packed S 1 (2^b*512) c (v^(2^b)):=by simpa only [one_mul,mul_zero,add_zero,zero_add] using p1.mul (pv.pow (2^b))
 have w1:Packed S 1 (2^b*512) c g:=by
  apply Packed.add
  ·apply Packed.scale
   simpa only [mul_zero,add_zero,zero_add] using ph.mul (pv.pow (2^b))
  simpa only [one_mul,mul_zero,add_zero,zero_add] using p1.mul (pu.pow (2^b))
 exact⟨⟨_,pow_ne_zero _ (pow_ne_zero _ f.en),by
    rw[natDegree_pow,natDegree_pow,<-mul_assoc,mul_comm (2^b) 512],w0⟩,
   ⟨g,by intro n;rw[n,natDegree_zero] at gd;unfold t at gd;omega,gd,w1⟩⟩
theorem lowerSlope79 {J e m q:F[X]} (hs:Sparse m) (hz:m.coeff 0=0)
 (eq:J=m*e+q) (bound:e.natDegree+1<=q.natDegree) (i:ℕ):
 (hasseD i J e).natDegree<=e.natDegree+q.natDegree-1:=by
 have sm:∀n:ℕ,(m^4).coeff n≠0->∃j,n=2^j:=by
  intro n nz
  by_cases nn:n=0
  ·subst n
   obtain⟨u,hu,h⟩:=uiL m 2 0 nz
   rw[show u=0 by norm_num at hu;omega,hz] at h
   contradiction
  exact(hs.twist 2) n (by omega) nz
 have le:4+4*(2^0*e.natDegree)<=(q^4).natDegree:=by rw[natDegree_pow];omega
 have pow:J^4=m^4*e^4+q^4:=by
  rw[eq,show 4=2^2 by decide,add_pow_char_pow _ _ 2,mul_pow]
 have v:=uCNV _ J e _ 0 i 4 (by decide) sm pow le
 rw[natDegree_pow] at v
 omega
theorem smallTail79 {J e m q:F[X]} (en:e≠0) (sm:Sparse m) (mz:m.coeff 0=0)
 (eq:J=m*e+q) (h:q.natDegree<=e.natDegree+1) (i:ℕ):
 (hasseD i J e).natDegree<=2*e.natDegree:=by
 by_cases le:e.natDegree+1<=q.natDegree
 ·have hh:=lowerSlope79 sm mz eq le i
  omega
 let M:=m+Polynomial.X
 let Q:=q+Polynomial.X*e
 have qd:Q.natDegree=1+e.natDegree:=by
  have v1:(Polynomial.X*e).natDegree=1+e.natDegree:=by rw[natDegree_mul X_ne_zero en,natDegree_X]
  unfold Q
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega),v1]
 have MM:Sparse M:=sm.add (u1C (by rw[natDegree_X];decide))
 have MZ:M.coeff 0=0:=by simp[M,coeff_add,mz]
 have eq':J=M*e+Q:=by
  unfold M Q
  rw[eq]
  linear_combination -CharTwo.add_self_eq_zero (Polynomial.X*e)
 have hh:=lowerSlope79 MM MZ eq' (by omega) i
 omega
theorem shift79 {J e m q:F[X]} (sm:Sparse m) (mz:m.coeff 0=0) (eq:J=m*e+q)
 {s:ℕ} (hp:s=2\/s=4\/s=8) (a:F):
 ∃u:F[X],Sparse u/\u.coeff 0=0/\J=u*e+(q+C a*(Polynomial.X^s*e)):=by
 refine⟨m+C a*Polynomial.X^s,?_,?_,?_⟩
 ·apply sm.add
  intro n _ nz
  by_cases g:n=s
  ·rw[g];rcases hp with rfl|rfl|rfl;exact⟨1,rfl⟩;exact⟨2,rfl⟩;exact⟨3,rfl⟩
  simp[coeff_C_mul,coeff_X_pow,g] at nz
 ·rw[coeff_add,coeff_C_mul,coeff_X_pow,if_neg (by omega),mz,mul_zero,add_zero]
 rw[eq]
 linear_combination -CharTwo.add_self_eq_zero (C a*(Polynomial.X^s*e))
theorem twoTail79 {J e m q:F[X]} (en:e≠0) (sm:Sparse m) (mz:m.coeff 0=0)
 (eq:J=m*e+q) (h:q.natDegree<=e.natDegree+2) (i:ℕ):
 (hasseD i J e).natDegree<=2*e.natDegree:=by
 by_cases le:q.natDegree<=e.natDegree+1
 ·exact smallTail79 en sm mz eq le i
 have pd:q.natDegree=e.natDegree+2:=by omega
 let w:=Polynomial.X^2*e
 have wn:w≠0:=mul_ne_zero (pow_ne_zero _ X_ne_zero) en
 have wd:w.natDegree=q.natDegree:=by
  unfold w
  rw[natDegree_mul (pow_ne_zero _ X_ne_zero) en,natDegree_X_pow,pd,add_comm]
 have nt:w.coeff q.natDegree≠0:=by rw[<-wd];exact leadingCoeff_ne_zero.mpr wn
 let a:=-q.coeff q.natDegree/w.coeff q.natDegree
 have cd:(q+C a*w).coeff q.natDegree=0:=by
  rw[coeff_add,coeff_C_mul,show a= -q.coeff q.natDegree/w.coeff q.natDegree from rfl,
   div_mul_cancel₀ _ nt,add_neg_cancel]
 have lt:(q+C a*w).natDegree<q.natDegree:=by
  apply lt_of_le_of_ne ((natDegree_add_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans wd.le)))
  intro hq
  rw[<-hq] at cd
  have nz:q+C a*w≠0:=by intro hz;rw[hz,natDegree_zero] at hq;omega
  exact(leadingCoeff_ne_zero.mpr nz) cd
 obtain⟨u,hu,zu,eu⟩:=shift79 sm mz eq (Or.inl rfl) a
 exact smallTail79 en hu zu eu (by unfold w at lt;omega) i
theorem pass128x79 (η:BF64 →+* F) (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
 (z y m d:ℤ) (ze:z=128*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,512*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 cases128x79 z y m d:=by
 unfold cases128x79
 by_cases top:4*z+4608<=y
 ·exact Or.inl top
 right
 by_cases big:8448<=y
 ·exact Or.inl big
 right
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have hd:(linear η high7).natDegree=4096:=udv η high7 12 uAS0.1 uAS0.2
 have ld:(linear η low7).natDegree=256:=udv η low7 8 uqC.1 uqC.2
 have sp:=ueW η high7
 have hz:(linear η high7).coeff 0=0:=by
  by_contra ne
  obtain⟨j,hj⟩:=usv η high7 0 ne
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 have hn:linear η high7≠0:=fun h0=>by rw[h0,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 16 (by omega)
 have u:Axis S 1 0 16 0 4096:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have pay (cut:Cut S ((108543+6*S.U.natDegree)/76)):76*m<=108543+6*y:=by
  have h:=bound _ cut
  omega
 have gaps :
   (∃q:ℕ,Odd q/\S.U.natDegree=512*S.e.natDegree+256*q) \/
   (∃q:ℕ,Odd q/\S.U.natDegree=512*S.e.natDegree+512*q) \/
   (∃q:ℕ,Odd q/\S.U.natDegree=512*S.e.natDegree+1024*q) \/
   S.U.natDegree=512*S.e.natDegree+2048\/S.U.natDegree=512*S.e.natDegree+4096:=by
  have hh:S.U.natDegree=512*S.e.natDegree+256\/S.U.natDegree=512*S.e.natDegree+512 \/
    S.U.natDegree=512*S.e.natDegree+1024\/S.U.natDegree=512*S.e.natDegree+1536 \/
    S.U.natDegree=512*S.e.natDegree+2048\/S.U.natDegree=512*S.e.natDegree+2560 \/
    S.U.natDegree=512*S.e.natDegree+3072\/S.U.natDegree=512*S.e.natDegree+3584 \/
    S.U.natDegree=512*S.e.natDegree+4096:=by omega
  rcases hh with h1|h1|h1|h1|h1|h1|h1|h1|h1
  ·exact .inl ⟨1,⟨0,rfl⟩,h1⟩
  ·exact .inr (.inl ⟨1,⟨0,rfl⟩,h1⟩)
  ·exact .inr (.inr (.inl ⟨1,⟨0,rfl⟩,h1⟩))
  ·exact .inr (.inl ⟨3,⟨1,rfl⟩,h1⟩)
  ·exact .inr (.inr (.inr (.inl h1)))
  ·exact .inr (.inl ⟨5,⟨2,rfl⟩,h1⟩)
  ·exact .inr (.inr (.inl ⟨3,⟨1,rfl⟩,h1⟩))
  ·exact .inr (.inl ⟨7,⟨3,rfl⟩,h1⟩)
  ·exact .inr (.inr (.inr (.inr h1)))
 rcases gaps with ⟨q,odd,hv⟩|⟨q,odd,hv⟩|⟨q,odd,hv⟩|hv|hv
 ·left
  have v:=(f.axes rfl (T:=256*q) (c:=32) hv (by omega)).2
  have cut:=rect72 u v 21 15 255 152 ((108543+6*S.U.natDegree)/76) 4 q
   rfl (by omega) odd (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  exact pay cut
 ·left
  have v:=(f.axes rfl (T:=512*q) (c:=32) hv (by omega)).2
  have cut:=rect72 u v 17 7 511 94 ((108543+6*S.U.natDegree)/76) 3 q
   rfl (by omega) odd (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  exact pay cut
 ·left
  have v:=(f.axes rfl (T:=1024*q) (c:=32) hv (by omega)).2
  have cut:=rect72 u v 18 3 1023 59 ((108543+6*S.U.natDegree)/76) 2 q
   rfl (by omega) odd (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  exact pay cut
 ·have pd:p.natDegree=S.e.natDegree+4:=by omega
  obtain⟨a,tail⟩:=trim72 f.en pd (by decide)
  by_cases lo:(p+C a*(Polynomial.X^4*S.e)).natDegree<=S.e.natDegree+2
  ·right;left;refine⟨by omega,reb 2048 (by omega) (by omega) ?_⟩
   intro i
   obtain⟨w,sw,zw,eq⟩:=shift79 sp hz f.ej (Or.inr (Or.inl rfl)) a
   have hh:=twoTail79 f.en sw zw eq lo i
   omega
  left
  have v:Axis S 1 1024 16 (1024*S.e.natDegree) 3072:=
   shiftAxis79 (a:=a) (s:=4) (b:=1) f hd sp ld rfl (Or.inr rfl) 16 3 (by omega) (by omega) (by decide)
  exact pay (rect72 u v 27 3 1023 76 _ 2 3 rfl rfl ⟨1,rfl⟩ (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide))
 ·have pd:p.natDegree=S.e.natDegree+8:=by omega
  obtain⟨a,tail⟩:=trim72 f.en pd (by decide)
  by_cases lo:(p+C a*(Polynomial.X^8*S.e)).natDegree<=S.e.natDegree+6
  ·right;right;refine⟨by omega,reb 1024 (by omega) (by omega) ?_⟩
   intro i
   obtain⟨w,sw,zw,eq⟩:=shift79 sp hz f.ej (Or.inr (Or.inr rfl)) a
   by_cases b:S.e.natDegree<=(p+C a*(Polynomial.X^8*S.e)).natDegree
   ·have hh:=uBDe sw zw eq b i
    omega
   have hh:=smallTail79 f.en sw zw eq (by omega) i
   omega
  left
  have v:Axis S 1 512 16 (512*S.e.natDegree) 3584:=
   shiftAxis79 (a:=a) (s:=8) (b:=0) f hd sp ld rfl (Or.inl rfl) 16 7 (by omega) (by omega) (by decide)
  exact pay (rect72 u v 20 7 511 91 _ 3 7 rfl rfl ⟨3,rfl⟩ (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide))
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ubl ubY ucB ubQ ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem give128x79 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L) (d:ℤ):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let z:ℤ:=B.den.natDegree
  let H:ℤ:=((2^j:ℕ):ℤ)
  (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-k))->k<=d)->min H 2048=128->cases128x79 z y (Mass (A.secondG B) U sites) d:=by
 intro U y z H reb hh
 have hj:j=7:=by
  have hp:((2^j:ℕ):ℤ)=128:=by unfold H at hh;omega
  have h:(2:ℕ)^j=2^7:=by exact_mod_cast hp
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 by_cases big:8448<=y
 ·exact Or.inr (Or.inl big)
 have ld:(linear emb low7).natDegree=256:=udv emb low7 8 uqC.1 uqC.2
 have hd:(linear emb high7).natDegree=4096:=udv emb high7 12 uAS0.1 uAS0.2
 obtain⟨S,a,f,ej,_,dy,_,dz,bound⟩:=uAHP A B 7 J e jn en gd ed num sites low7 high7 4096
  (by decide) ld split7
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change Frame S 512 4096 (linear emb high7) (linear emb low7) a at f
 have de:S.e=e:=by
  have dx:=A.u0d B 7 J e gd ed (linear emb low7) (linear emb high7) ld split7
  change U.natDegree=max (256+4*B.den.natDegree) (512*(J+linear emb high7*e).natDegree) at dx
  have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  have eq:linear emb high7*(S.e-e)=J+linear emb high7*e-a:=by
   rw[<-ej,f.ej]
   linear_combination -(linear emb high7*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have hn:linear emb high7≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
  have le:=(natDegree_sub_le (J+linear emb high7*e) a)
  rw[<-eq,natDegree_mul hn (sub_ne_zero.mpr ne),hd] at le
  unfold y at big
  omega
 apply pass128x79 emb f z y _ d (by unfold z;omega) (by unfold y;omega)
   (fun t ht=>bound t (f.witness ht))
 intro k ok low cap
 apply reb k ok low
 intro i
 change 512*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
 rw[hasseD_map,natDegree_map_eq_of_injective (algebraMap K L).injective,<-ej,<-de]
 exact cap i
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
section ProofsShiftNative73
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ubl ubY ucB ubQ ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uCZZ (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L) (d:ℤ):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let z:ℤ:=B.den.natDegree
  let H:ℤ:=((2^j:ℕ):ℤ)
  2*H<=d->4*z+d<=y ->
  (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-d)) ->
  (∀k:ℤ,k=512\/k=4096->4*z+k<=y->
   (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-k))->k<=d)->min H 2048=128->uxY.Shape z y (Mass (A.secondG B) U sites) d:=by
 intro U y z H early lim cap0 reb hh
 have hj:j=7:=by
  have hp:((2^j:ℕ):ℤ)=128:=by unfold H at hh;omega
  have h:(2:ℕ)^j=2^7:=by exact_mod_cast hp
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 by_cases big:12032<=y
 ·exact Or.inr (.inl big)
 have ld:(linear emb low7).natDegree=256:=udv emb low7 8 uqC.1 uqC.2
 have hd:(linear emb high7).natDegree=4096:=udv emb high7 12 uAS0.1 uAS0.2
 obtain⟨S,a,f,ej,_,dy,_,dz,bound⟩:=uAHP A B 7 J e jn en gd ed num sites low7 high7 4096
  (by decide) ld split7
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change Frame S 512 4096 (linear emb high7) (linear emb low7) a at f
 have de:S.e=e:=by
  have dx:=A.u0d B 7 J e gd ed (linear emb low7) (linear emb high7) ld split7
  change U.natDegree=max (256+4*B.den.natDegree) (512*(J+linear emb high7*e).natDegree) at dx
  have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  have eq:linear emb high7*(S.e-e)=J+linear emb high7*e-a:=by
   rw[<-ej,f.ej]
   linear_combination -(linear emb high7*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have hn:linear emb high7≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
  have le:=(natDegree_sub_le (J+linear emb high7*e) a)
  rw[<-eq,natDegree_mul hn (sub_ne_zero.mpr ne),hd] at le
  unfold y at big
  omega
 have hh0:H=128:=by unfold H;norm_num
 have conv (k:ℤ) (ok:k=512\/k=4096) (low:4*z+k<=y)
    (cap:∀i,512*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k)):k<=d:=by
  apply reb k ok low
  intro i
  change 512*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[hasseD_map,natDegree_map_eq_of_injective (algebraMap K L).injective,<-ej,<-de]
  exact cap i
 apply uxY.pass emb f z y _ d (by unfold z;omega) (by unfold y;omega) (by omega) _
   (fun t ht=>bound t (f.witness ht)) conv
 intro dv
 have py:512∣y:=by unfold y;omega
 have pz:128∣z:=by unfold z;omega
 apply reb 512 (.inl rfl) (by omega)
 intro i
 have h:=cap0 i
 rw[hh0] at h ⊢
 omega
end ProximityPrize.SubmissionBinaryLower.ucG.umB
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
private theorem lower78 (f:ℕ→ℤ) (y z t:ℤ) (nn:0<=t) (bound:4*z+t<=y)
 (cap:∀i,f i<=8*z+(y-4*z-t)):
 ∃d:ℤ,0<=d/\0<=y-4*z-d/\(∀i,f i<=8*z+(y-4*z-d)) /\
 (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d)/\t<=d /\
 (∀k:ℤ,k=512\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d):=by
 obtain⟨d,dn,rest,ok,top,ex⟩:=plus72 f y z t nn bound cap
 by_cases h:d<512/\4*z+512<=y/\(∀i,f i<=8*z+(y-4*z-512))
 ·refine⟨512,by decide,by omega,h.2.2,?_,by omega,?_⟩
  ·intro k a b c;exact(top k a b c).trans h.1.le
  ·rintro k (rfl|rfl) b c
   ·exact le_rfl
   ·exact(top _ (.inr (.inr rfl)) b c).trans h.1.le
 refine⟨d,dn,rest,ok,top,ex,?_⟩
 rintro k (rfl|rfl) b c
 ·by_contra! bd;exact h ⟨bd,b,c⟩
 ·exact top _ (.inr (.inr rfl)) b c
theorem baseCr9x79 (f:ℕ→ℤ) (y z t:ℤ) (nn:0<=t) (bound:4*z+t<=y)
 (cap:∀i,f i<=8*z+(y-4*z-t)):
 ∃d:ℤ,0<=d/\0<=y-4*z-d/\(∀i,f i<=8*z+(y-4*z-d)) /\
 (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d)/\t<=d /\
 (∀k:ℤ,k=512\/k=4096\/k=7168->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d):=by
 obtain⟨d,dn,rest,ok,top,ex,base⟩:=lower78 f y z t nn bound cap
 by_cases h:d<7168/\4*z+7168<=y/\(∀i,f i<=8*z+(y-4*z-7168))
 ·refine⟨7168,by decide,by omega,h.2.2,?_,by omega,?_⟩
  ·intro k a b c;exact(top k a b c).trans h.1.le
  ·intro k a b c;omega
 refine⟨d,dn,rest,ok,top,ex,?_⟩
 rintro k (rfl|rfl|rfl) b c
 ·exact base _ (.inl rfl) b c
 ·exact base _ (.inr rfl) b c
 ·by_contra! bd;exact h ⟨bd,b,c⟩
theorem uCrW (f:ℕ→ℤ) (y z t:ℤ) (nn:0<=t) (bound:4*z+t<=y)
 (cap:∀i,f i<=8*z+(y-4*z-t)):
 ∃d:ℤ,0<=d/\0<=y-4*z-d/\(∀i,f i<=8*z+(y-4*z-d)) /\
 (∀k:ℤ,(k=1024\/k=2048\/k=4096)\/k=4608->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d)/\t<=d /\
 (∀k:ℤ,k=512\/k=4096\/k=7168->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d):=by
 obtain⟨d,dn,rest,ok,top,ex,base⟩:=baseCr9x79 f y z t nn bound cap
 by_cases h:d<4608/\4*z+4608<=y/\(∀i,f i<=8*z+(y-4*z-4608))
 ·refine⟨4608,by decide,by omega,h.2.2,?_,by omega,?_⟩
  ·intro k a b c;omega
  ·intro k a b c;exact(base k a b c).trans h.1.le
 refine⟨d,dn,rest,ok,?_,ex,base⟩
 rintro k (a|rfl) b c
 ·exact top k a b c
 ·by_contra! bd;exact h ⟨bd,b,c⟩
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsShiftNative73
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def inv16x79:List BF64:=[elt 5234313607304865334,elt 4682110348290962813,elt 12421885778444906359,elt 5198422475941132478,elt 1552875386710717153,elt 9371213447868278018,elt 17397176983629655782,elt 7882995120300699053]
theorem rev16x79:(mix low6 inv16x79).take 8=[1,0,0,0,0,0,0,0]:=by decide +kernel
variable {R:Type} [CommRing R] [CharP R 2]
theorem nil16x79 (ι:BF64 →+* R) (xs:List BF64) (y:R) (nil:y^256=0):
 (leval ι xs y)^256=0:=by
 induction xs generalizing y with
 | nil=>simp[leval]
 | cons c cs ih=>
  rw[leval,show 256=2^8 by decide,add_pow_char_pow,show (2:ℕ)^8=256 by decide,mul_pow,nil,
    ih (y^2) (by rw[<-pow_mul,mul_comm,pow_mul,nil,zero_pow (by decide)])]
  simp
abbrev Ix16x79:=Fin 3×Fin 8
def leaf16x79 (p l:F[X]) (u:F) (i:Ix16x79):F[X]:=
 C u^(2-i.1.val)*p^i.1.val*l^i.2.val
def lin16x79 (a b c:F) (t:F[X]):F[X]:=C a*t+C b*t^2+C c*t^4
theorem move16x79 (η:BF64 →+* F) (u a b c:F) (w:Ix16x79->F)
 (dv:(Polynomial.X:F[X])^256∣∑i,C (w i)*leaf16x79 (lin16x79 a b c Polynomial.X) (linear η low6) u i):
 (Polynomial.X:F[X])^256∣∑i,C (w i)*leaf16x79 (lin16x79 a b c (linear η inv16x79)) Polynomial.X u i:=by
 let I:=Ideal.span ({((Polynomial.X:F[X])^256)}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 let z:F →+* A:=q.comp C
 rw[<- Ideal.mem_span_singleton,<- Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs|ht
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 letI:CharP A 2:=charP_of_injective_ringHom z.injective 2
 let y:=q Polynomial.X
 let τ:=z.comp η
 let x:=leval τ inv16x79 y
 have ny:y^256=0:=by
  unfold y
  rw[<-map_pow];exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have nx:x^256=0:=by
  exact nil16x79 _ _ _ ny
 let ρ:=eval₂RingHom z x
 have lo:ρ (linear η low6)=q Polynomial.X:=by
  rw[show ρ (linear η low6)=(linear η low6).eval₂ z x from rfl,u0T]
  change leval τ low6 (leval τ inv16x79 y)=y
  rw[<-mix_val,uBPk τ _ 8 y ny,rev16x79]
  simp[leval]
 have hi:ρ Polynomial.X=q (linear η inv16x79):=by
  have ph:eval₂RingHom z y=q:=by ext<;>simp[z,y]
  conv=>rhs;rw[<-ph]
  rw[show ρ Polynomial.X=x by simp[ρ],coe_eval₂RingHom,u0T]<;>rfl
 have cc (a:F):ρ (C a)=q (C a):=by simp[ρ,z]
 obtain⟨g,hg⟩:=dv
 have s:=congrArg ρ hg
 rw[map_mul,map_pow,show ρ Polynomial.X=x by simp[ρ],nx,zero_mul] at s
 simpa only [leaf16x79,lin16x79,map_add,map_sum,map_mul,map_sub,map_pow,lo,hi,cc] using s
def h16x79 (i n:ℕ):BF64:=atIndex (shift i inv16x79) n
theorem inj16x79 (η:BF64 →+* F) (x y z u:F)
 (h:∀n:ℕ,4<=n->n<=7->x*η (h16x79 0 n)+y*η (h16x79 1 n)+z*η (h16x79 2 n)+u*η (h16x79 3 n)=0):
 x=0/\y=0/\z=0/\u=0:=by
 have h4:=h 4 (by decide) (by decide)
 have h5:=h 5 (by decide) (by decide)
 have h6:=h 6 (by decide) (by decide)
 have h7:=h 7 (by decide) (by decide)
 refine⟨?_,?_,?_,?_⟩
 ·let d4:BF64:=elt 9852189369553903302
  let d5:BF64:=elt 10551093585062282757
  let d6:BF64:=elt 6225932530989909627
  let d7:BF64:=elt 10668127917730941827
  have v0:d4*h16x79 0 4+d5*h16x79 0 5+d6*h16x79 0 6+d7*h16x79 0 7=1:=by unfold d4 d5 d6 d7;decide +kernel
  have c0:=congrArg η v0
  simp only[map_mul,map_add,map_one,map_zero] at c0
  have v1:d4*h16x79 1 4+d5*h16x79 1 5+d6*h16x79 1 6+d7*h16x79 1 7=0:=by unfold d4 d5 d6 d7;decide +kernel
  have c1:=congrArg η v1
  simp only[map_mul,map_add,map_one,map_zero] at c1
  have v2:d4*h16x79 2 4+d5*h16x79 2 5+d6*h16x79 2 6+d7*h16x79 2 7=0:=by unfold d4 d5 d6 d7;decide +kernel
  have c2:=congrArg η v2
  simp only[map_mul,map_add,map_one,map_zero] at c2
  have v3:d4*h16x79 3 4+d5*h16x79 3 5+d6*h16x79 3 6+d7*h16x79 3 7=0:=by unfold d4 d5 d6 d7;decide +kernel
  have c3:=congrArg η v3
  simp only[map_mul,map_add,map_one,map_zero] at c3
  linear_combination η d4*h4+η d5*h5+η d6*h6+η d7*h7-x*c0-y*c1-z*c2-u*c3
 ·let d4:BF64:=elt 16901027810156622583
  let d5:BF64:=elt 15646479096474099371
  let d6:BF64:=elt 1875273771375939657
  let d7:BF64:=elt 16562309585555780961
  have v0:d4*h16x79 0 4+d5*h16x79 0 5+d6*h16x79 0 6+d7*h16x79 0 7=0:=by unfold d4 d5 d6 d7;decide +kernel
  have c0:=congrArg η v0
  simp only[map_mul,map_add,map_one,map_zero] at c0
  have v1:d4*h16x79 1 4+d5*h16x79 1 5+d6*h16x79 1 6+d7*h16x79 1 7=1:=by unfold d4 d5 d6 d7;decide +kernel
  have c1:=congrArg η v1
  simp only[map_mul,map_add,map_one,map_zero] at c1
  have v2:d4*h16x79 2 4+d5*h16x79 2 5+d6*h16x79 2 6+d7*h16x79 2 7=0:=by unfold d4 d5 d6 d7;decide +kernel
  have c2:=congrArg η v2
  simp only[map_mul,map_add,map_one,map_zero] at c2
  have v3:d4*h16x79 3 4+d5*h16x79 3 5+d6*h16x79 3 6+d7*h16x79 3 7=0:=by unfold d4 d5 d6 d7;decide +kernel
  have c3:=congrArg η v3
  simp only[map_mul,map_add,map_one,map_zero] at c3
  linear_combination η d4*h4+η d5*h5+η d6*h6+η d7*h7-x*c0-y*c1-z*c2-u*c3
 ·let d4:BF64:=elt 8666512855165517505
  let d5:BF64:=elt 16117401597270136847
  let d6:BF64:=elt 7777320331367668675
  let d7:BF64:=elt 15100618198808221588
  have v0:d4*h16x79 0 4+d5*h16x79 0 5+d6*h16x79 0 6+d7*h16x79 0 7=0:=by unfold d4 d5 d6 d7;decide +kernel
  have c0:=congrArg η v0
  simp only[map_mul,map_add,map_one,map_zero] at c0
  have v1:d4*h16x79 1 4+d5*h16x79 1 5+d6*h16x79 1 6+d7*h16x79 1 7=0:=by unfold d4 d5 d6 d7;decide +kernel
  have c1:=congrArg η v1
  simp only[map_mul,map_add,map_one,map_zero] at c1
  have v2:d4*h16x79 2 4+d5*h16x79 2 5+d6*h16x79 2 6+d7*h16x79 2 7=1:=by unfold d4 d5 d6 d7;decide +kernel
  have c2:=congrArg η v2
  simp only[map_mul,map_add,map_one,map_zero] at c2
  have v3:d4*h16x79 3 4+d5*h16x79 3 5+d6*h16x79 3 6+d7*h16x79 3 7=0:=by unfold d4 d5 d6 d7;decide +kernel
  have c3:=congrArg η v3
  simp only[map_mul,map_add,map_one,map_zero] at c3
  linear_combination η d4*h4+η d5*h5+η d6*h6+η d7*h7-x*c0-y*c1-z*c2-u*c3
 ·let d4:BF64:=elt 3839889553618949814
  let d5:BF64:=elt 16448715316047551500
  let d6:BF64:=elt 4956337589564697328
  let d7:BF64:=elt 8853127383444743755
  have v0:d4*h16x79 0 4+d5*h16x79 0 5+d6*h16x79 0 6+d7*h16x79 0 7=0:=by unfold d4 d5 d6 d7;decide +kernel
  have c0:=congrArg η v0
  simp only[map_mul,map_add,map_one,map_zero] at c0
  have v1:d4*h16x79 1 4+d5*h16x79 1 5+d6*h16x79 1 6+d7*h16x79 1 7=0:=by unfold d4 d5 d6 d7;decide +kernel
  have c1:=congrArg η v1
  simp only[map_mul,map_add,map_one,map_zero] at c1
  have v2:d4*h16x79 2 4+d5*h16x79 2 5+d6*h16x79 2 6+d7*h16x79 2 7=0:=by unfold d4 d5 d6 d7;decide +kernel
  have c2:=congrArg η v2
  simp only[map_mul,map_add,map_one,map_zero] at c2
  have v3:d4*h16x79 3 4+d5*h16x79 3 5+d6*h16x79 3 6+d7*h16x79 3 7=1:=by unfold d4 d5 d6 d7;decide +kernel
  have c3:=congrArg η v3
  simp only[map_mul,map_add,map_one,map_zero] at c3
  linear_combination η d4*h4+η d5*h5+η d6*h6+η d7*h7-x*c0-y*c1-z*c2-u*c3
theorem sparseCol16x79 (η:BF64 →+* F) (s n:ℕ) (hn:4<=n) (hm:n<=7)
 (j t:Fin 8):(linear η (shift s inv16x79)).coeff (2^n+j.val-t.val)=
  if t=j then η (h16x79 s n) else 0:=by
 split
 ·subst t;rw[Nat.add_sub_cancel,uek]<;>rfl
 by_contra nz
 obtain⟨k,hk⟩:=usv η _ _ nz
 have lg:2^3<=(2:ℕ)^(n-1):=Nat.pow_le_pow_right (by decide) (by omega)
 have succ:2^n=2^(n-1)*2:=by rw[<-pow_succ,Nat.sub_add_cancel (by omega)]
 norm_num at lg
 rcases lt_trichotomy k n with h|h|h
 ·have v:2^k<=(2:ℕ)^(n-1):=Nat.pow_le_pow_right (by decide) (by omega)
  omega
 ·subst k;omega
 have v:2^n*2<=(2:ℕ)^k:=by rw[<-pow_succ];exact Nat.pow_le_pow_right (by decide) (by omega)
 omega
theorem basisCol16x79 (η:BF64 →+* F) (u a b c:F) (un:u≠0)
 (w:Ix16x79->F) (j:Fin 8)
 (dv:(Polynomial.X:F[X])^256∣∑i,C (w i)*leaf16x79 (lin16x79 a b c (linear η inv16x79)) Polynomial.X u i)
 (n:ℕ) (hn:4<=n) (hm:n<=7):
 (w (1,j)*u*a)*η (h16x79 0 n)+(w (1,j)*u*b+w (2,j)*a^2)*η (h16x79 1 n)+
 (w (1,j)*u*c+w (2,j)*b^2)*η (h16x79 2 n)+(w (2,j)*c^2)*η (h16x79 3 n)=0:=by
 let p:=lin16x79 a b c (linear η inv16x79)
 have d0:p=C a*linear η (shift 0 inv16x79)+C b*linear η (shift 1 inv16x79)+C c*linear η (shift 2 inv16x79):=by
  unfold p lin16x79
  rw[<-ujc η 0,<-ujc η 1,<-ujc η 2,pow_zero,pow_one]
  all_goals rfl
 have d1:p^2=C (a^2)*linear η (shift 1 inv16x79)+C (b^2)*linear η (shift 2 inv16x79)+C (c^2)*linear η (shift 3 inv16x79):=by
  unfold p lin16x79
  rw[CharTwo.add_sq,CharTwo.add_sq,mul_pow,mul_pow,mul_pow,<-map_pow,<-map_pow,<-map_pow,<-pow_mul,<-pow_mul,
   <-ujc η 1,<-ujc η 2,<-ujc η 3]
  all_goals rfl
 let m:=2^n+j.val
 have v:2^4<=(2:ℕ)^n:=Nat.pow_le_pow_right (by decide) hn
 have v':(2:ℕ)^n<=2^7:=Nat.pow_le_pow_right (by decide) hm
 norm_num at v v'
 have z:=X_pow_dvd_iff.mp dv m (by unfold m;omega)
 have big (t:Fin 8):t.val<m:=by unfold m;omega
 let W (t:Fin 8):=(∑i:Fin 3,C (w (i,t))*leaf16x79 p Polynomial.X u (i,t))
 have one (t:Fin 8):(W t).coeff m=if t=j then
  (w (1,j)*u*a)*η (h16x79 0 n)+(w (1,j)*u*b+w (2,j)*a^2)*η (h16x79 1 n)+
  (w (1,j)*u*c+w (2,j)*b^2)*η (h16x79 2 n)+(w (2,j)*c^2)*η (h16x79 3 n) else 0:=by
  have tt:m-t.val≠0:=by have:=big t;omega
  simp only[W,Fin.sum_univ_three,leaf16x79,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 from rfl,
   Nat.sub_zero,show 2-1=1 by decide,show 2-2=0 by decide,pow_zero,pow_one,mul_one,one_mul,
   <-map_pow C,coeff_add,coeff_C_mul,coeff_mul_X_pow',if_pos (big t).le,coeff_C,if_neg tt]
  rw[d1,d0]
  simp only [coeff_add,coeff_C_mul,m,sparseCol16x79 η _ _ hn hm]
  split<;>subst_vars<;>ring
 rw[Fintype.sum_prod_type,Finset.sum_comm] at z
 change (∑t:Fin 8,W t).coeff m=0 at z
 rw[finsetSum_coeff] at z
 simp_rw[one] at z
 simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true] using z
theorem rank16x79 (η:BF64 →+* F) (u a b c:F) (un:u≠0) (nz:a≠0\/b≠0\/c≠0):
 Test 256 (leaf16x79 (lin16x79 a b c Polynomial.X) (linear η low6) u):=by
 intro w dv
 have z:=move16x79 η u a b c w dv
 have sol (j:Fin 8):w (1,j)=0/\w (2,j)=0:=by
  obtain⟨x0,x1,x2,x3⟩:=inj16x79 η _ _ _ _ (basisCol16x79 η u a b c un w j z)
  by_cases cc:c=0
  ·rw[cc,mul_zero,zero_add] at x2
   by_cases bb:b=0
   ·have aa:a≠0:=nz.resolve_right (fun h=>h.elim (fun w=>w bb) (fun w=>w cc))
    rw[bb,mul_zero,zero_add] at x1
    exact⟨(mul_eq_zero.mp ((mul_eq_zero.mp x0).resolve_right aa)).resolve_right un,
     (mul_eq_zero.mp x1).resolve_right (pow_ne_zero _ aa)⟩
   have vanish:=(mul_eq_zero.mp x2).resolve_right (pow_ne_zero _ bb)
   rw[vanish,zero_mul,add_zero] at x1
   exact⟨(mul_eq_zero.mp ((mul_eq_zero.mp x1).resolve_right bb)).resolve_right un,vanish⟩
  have vanish:=(mul_eq_zero.mp x3).resolve_right (pow_ne_zero _ cc)
  rw[vanish,zero_mul,add_zero] at x2
  exact⟨(mul_eq_zero.mp ((mul_eq_zero.mp x2).resolve_right cc)).resolve_right un,vanish⟩
 rintro⟨i,j⟩
 fin_cases i
 ·have cj:=X_pow_dvd_iff.mp z j.val (by omega)
  have van1 (t:Fin 8):w (1,t)=0:=(sol t).1
  have van2 (t:Fin 8):w (2,t)=0:=(sol t).2
  rw[Fintype.sum_prod_type,Fin.sum_univ_three] at cj
  simp only [van1,van2,map_zero,zero_mul,Finset.sum_const_zero,add_zero,leaf16x79,Fin.val_zero,
    Nat.sub_zero,pow_zero,mul_one,<-map_pow C,finsetSum_coeff,coeff_C_mul,coeff_X_pow] at cj
  simp only [Fin.val_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at cj
  exact(mul_eq_zero.mp cj).resolve_right (pow_ne_zero _ un)
 ·exact(sol j).1
 ·exact(sol j).2
def diff16x79 (p:F[X]):F[X][X]:=step p-here p
theorem decomp16x79 (p:F[X]) (r:ℕ):
 (diff16x79 p).coeff r=hasseDeriv r p-C (p.coeff r):=by
 unfold diff16x79 step here
 rw[coeff_sub,<-taylor_apply,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X,coeff_map]
theorem coeff16x79 (p:F[X]) (r j:ℕ):
 ((diff16x79 p).coeff r).coeff j≠0↔0<j /\ ¬2∣(j+r).choose r/\p.coeff (j+r)≠0:=by
 rw[decomp16x79,coeff_sub,hasseDeriv_coeff,coeff_C]
 by_cases j0:j=0
 ·subst j;simp
 rw[if_neg j0,sub_zero]
 exact⟨fun h=>⟨Nat.pos_of_ne_zero j0,fun u=>h (by rw[(CharP.cast_eq_zero_iff F 2 _).mpr u,zero_mul]),
  fun u=>h (by rw[u,mul_zero])⟩,fun h=>mul_ne_zero (fun hn=>h.2.1 ((CharP.cast_eq_zero_iff F 2 _).mp hn)) h.2.2⟩
theorem peaks16x79 (p:F[X]) (m:ℕ) (mn:0<m) (mm:m<=16) (nz:p.coeff m≠0):
 (∃i:ℕ,m=2^i) \/ ∃r:ℕ,0<r/\r<m/\r<=(diff16x79 p).natDegree:=by
 have tab:∀i:Fin 17,0 < i.val->(∃j:Fin 5,i.val=2^j.val) \/
   ∃r:Fin 16,0<r.val/\r.val < i.val /\ ¬2∣i.val.choose r.val:=by decide +kernel
 rcases tab ⟨m,by omega⟩ mn with ⟨i,v⟩|⟨r,rp,rm,odd⟩
 ·exact Or.inl ⟨_,v⟩
 change r.val<m at rm
 change ¬2∣m.choose r.val at odd
 right
 refine⟨r.val,rp,rm,?_⟩
 by_contra! gt
 have h:((diff16x79 p).coeff r.val).coeff (m-r.val)≠0:=by
  rw[coeff16x79,Nat.sub_add_cancel rm.le];exact⟨by omega,odd,nz⟩
 rw[coeff_eq_zero_of_natDegree_lt gt,coeff_zero] at h
 exact h rfl
theorem high16x79 (p:F[X]) (dp:p.natDegree<=16) (r:ℕ)
 (dr:(diff16x79 p).natDegree=r) (rp:0<r):
 r<=14 /\ ∃a b c:F,(a≠0\/b≠0\/c≠0) /\
 (diff16x79 p).coeff r=C a*Polynomial.X+C b*Polynomial.X^2+C c*Polynomial.X^4:=by
 let q:=(diff16x79 p).coeff r
 have nz:q≠0:=by
  unfold q
  rw[<-dr]
  exact leadingCoeff_ne_zero.mpr (by intro h;rw[h,natDegree_zero] at dr;omega)
 have col (j:ℕ) (hn:q.coeff j≠0):r<=14/\(j=1\/j=2\/j=4):=by
  obtain⟨jp,odd,pn⟩:=(coeff16x79 p r j).mp hn
  have sm:j+r<=16:=(le_natDegree_of_ne_zero pn).trans dp
  have tab:∀i n:Fin 17,0 < i.val->i.val < n.val-> ¬2∣n.val.choose i.val->
     (i.val<=14/\(n.val=i.val+1\/n.val=i.val+2\/n.val=i.val+4)) \/
     ∃k:Fin 16,i.val < k.val/\k.val < n.val /\ ¬2∣n.val.choose k.val:=by decide +kernel
  rcases tab ⟨r,by omega⟩ ⟨j+r,by omega⟩ rp (show r<j+r by omega) odd with good|⟨k,hk,kn,ok⟩
  ·change r<=14/\(j+r=r+1\/j+r=r+2\/j+r=r+4) at good
   omega
  change r < k.val at hk
  change k.val<j+r at kn
  change ¬2∣(j+r).choose k.val at ok
  have hh:((diff16x79 p).coeff k.val).coeff (j+r-k.val)≠0:=by
   rw[coeff16x79,Nat.sub_add_cancel kn.le]
   exact⟨by omega,ok,pn⟩
  rw[coeff_eq_zero_of_natDegree_lt (dr.trans_lt hk),coeff_zero] at hh
  exact(hh rfl).elim
 have eq:q=C (q.coeff 1)*Polynomial.X+C (q.coeff 2)*Polynomial.X^2+C (q.coeff 4)*Polynomial.X^4:=by
  ext i
  by_cases hit:i=1\/i=2\/i=4
  ·rcases hit with rfl|rfl|rfl<;>simp[coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  have zz:q.coeff i=0:=by by_contra h;exact hit (col i h).2
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,if_neg (show 1≠i by omega),if_neg (show i≠2 by omega),if_neg (show i≠4 by omega),mul_zero,add_zero,zz]
 have main:q.coeff q.natDegree≠0:=leadingCoeff_ne_zero.mpr nz
 refine⟨(col _ main).1,_,_,_,?_,eq⟩
 by_contra! ne
 apply nz
 simpa only[ne.1,ne.2.1,ne.2.2,map_zero,zero_mul,zero_add] using eq
variable {S:Source F} {h l p:F[X]}
theorem via16x79 (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192)
 (A q:F[X]) (dq:q.natDegree<=S.e.natDegree) (de:q+S.e*A=p)
 (da:A.natDegree<=16) (r:ℕ) (dr:(step A-here A).natDegree=r) (rp:0<r) (rr:r<=14)
 (rank:Test 256 (leaf16x79 (C (S.e.coeff S.e.natDegree)*(step A-here A).coeff r) l (S.e.coeff S.e.natDegree)))
 (k B:ℕ) (cheap:2*(S.e.natDegree+r)+k<=B)
 (high:16384+7*S.U.natDegree+k<(B+1)*23)
 (count:(2*(S.e.natDegree+r)+k+1)*23<24*(k+1)):Cut S B:=by
 by_contra no
 let c:=S.e.natDegree+r
 let v:=S.e^S.ℓ
 let t:=here S.e*(C h+(step A-here A))-here q
 let u:=here S.e*(Polynomial.X+C Polynomial.X)^r
 let W (i:Ix16x79):F[X][X]:=u^(2-i.1.val)*t^i.1.val*C (l^i.2.val)
 let T (i:Ix16x79):F[X]:=(Polynomial.X^r)^(2-i.1.val)*(h+A)^i.1.val*(S.U^i.2.val*v^(7-i.2.val))
 have tx:(C h+(step A-here A)).natDegree<=r:=(natDegree_add_le _ _).trans (max_le (by simp) dr.le)
 have hdq:(here q).natDegree<c:=lt_of_le_of_lt ((here_deg _).trans dq) (by unfold c;omega)
 have td:t.natDegree<=c:=(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add (here_deg _) tx)) hdq.le)
 have xp:((Polynomial.X:F[X][X])+C Polynomial.X).natDegree<=1:=(natDegree_add_le _ _).trans (by simp)
 have ud:u.natDegree<=c:=by
  unfold u c
  refine natDegree_mul_le.trans (Nat.add_le_add (here_deg _) ?_)
  simpa using natDegree_pow_le_of_le r xp
 have sum2 (i:Ix16x79):(2-i.1.val)*c+i.1.val*c=2*c:=by
  rw[<-add_mul,Nat.sub_add_cancel (by omega)]
 apply via (c:=2*c) no W T (16384+7*S.U.natDegree) 2 (7*S.ℓ) _ _ _ _ cheap (by decide)
    (by rw[f.len];decide) high (by simpa [Ix16x79] using count)
 ·intro i
  refine(natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw[natDegree_pow,natDegree_pow,<-sum2 i]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ud) (Nat.mul_le_mul_left _ td)
 ·intro i
  have vd:v.natDegree<=S.U.natDegree:=by
   unfold v
   rw[natDegree_pow,f.len,f.top];omega
  refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
  ·rw[natDegree_pow,natDegree_X_pow,natDegree_pow]
   have hx:(h+A).natDegree<=8192:=(natDegree_add_le _ _).trans (by omega)
   have hh:=Nat.add_le_add (Nat.mul_le_mul_left (2-i.1.val) (show r<=8192 by omega)) (Nat.mul_le_mul_left i.1.val hx)
   omega
  rw[natDegree_pow,natDegree_pow]
  refine(Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ vd)).trans ?_
  rw[<-add_mul,Nat.add_sub_of_le (by omega)]
 ·intro R _ _ σ x y nil hj hu he i
  have ej:(S.e.eval₂ σ x)*((eval₂RingHom σ (x+y)) (h+A))=see σ x y t:=by
   rw[f.ej,<-de,eval₂_add,eval₂_mul,eval₂_add,eval₂_mul] at hj
   rw[coe_eval₂RingHom,eval₂_add,f.high R σ x y]
   unfold t
   rw[map_sub,map_mul,see_here,map_add,see_eval,map_sub,see_step,see_here,see_here]
   linear_combination hj
  have eu0:see σ x y u=S.e.eval₂ σ x*((eval₂RingHom σ (x+y)) Polynomial.X)^r:=by
   unfold u
   rw[map_mul,see_here,map_pow,map_add,see_X,see_eval,eval₂_X,coe_eval₂RingHom,eval₂_X]
  obtain⟨j,hj'⟩:=f.pow
  have np:=nil
  rw[f.len,hj'] at np
  have ev:(eval₂RingHom σ (x+y)) v=(S.e.eval₂ σ x)^S.ℓ:=by
   unfold v
   rw[map_pow,f.len,hj',coe_eval₂RingHom,step_pow σ x y j np]
  have eu:(eval₂RingHom σ (x+y)) S.U=(S.e.eval₂ σ x)^S.ℓ*l.eval₂ σ y:=by
   rw[f.eu,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.len,hj'] at hu
   rw[f.eu,map_add,map_mul,map_pow,map_pow,f.len,hj']
   simp only[coe_eval₂RingHom,step_pow σ x y j np,f.low R σ x y]
   linear_combination hu
  unfold T W
  have te:(S.e.eval₂ σ x)^(2-i.1.val)*(S.e.eval₂ σ x)^i.1.val=(S.e.eval₂ σ x)^2:=by
   rw[<-pow_add,Nat.sub_add_cancel (by omega)]
  have tu:((S.e.eval₂ σ x)^S.ℓ)^i.2.val*((S.e.eval₂ σ x)^S.ℓ)^(7-i.2.val)=(S.e.eval₂ σ x)^(7*S.ℓ):=by
   rw[<-pow_add,Nat.add_sub_of_le (by omega),pow_mul']
  rw[map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,map_pow,ev,eu,
    map_mul,map_mul,map_pow,map_pow,eu0,<-ej,see_eval,eval₂_pow]
  rw[mul_pow,mul_pow,mul_pow,<-te,<-tu]
  ring
 ·rw[f.len]
  have uc:u.coeff c=C (S.e.coeff S.e.natDegree):=by
   have hx:(((Polynomial.X:F[X][X])+C Polynomial.X)^r).natDegree<=r:=by simpa using natDegree_pow_le_of_le r xp
   unfold u c
   rw[coeff_mul_add_eq_of_natDegree_le (here_deg S.e) hx]
   have hh:(((Polynomial.X:F[X][X])+C Polynomial.X)^r).coeff r=1:=by
    simpa [coeff_add,coeff_C,coeff_X] using coeff_pow_of_natDegree_le (m:=r) xp
   rw[hh,mul_one,here,coeff_map]
  have tc:t.coeff c=C (S.e.coeff S.e.natDegree)*(step A-here A).coeff r:=by
   unfold t
   rw[coeff_sub,coeff_eq_zero_of_natDegree_lt hdq,sub_zero]
   unfold c
   rw[coeff_mul_add_eq_of_natDegree_le (here_deg S.e) tx,here,coeff_map,coeff_add,coeff_C,if_neg (by omega),zero_add]
  have top:(fun i:Ix16x79=>(W i).coeff (2*c))=leaf16x79 (C (S.e.coeff S.e.natDegree)*(step A-here A).coeff r) l (S.e.coeff S.e.natDegree):=by
   funext i
   unfold W leaf16x79
   rw[coeff_mul_C,<-sum2 i,coeff_mul_add_eq_of_natDegree_le
    (natDegree_pow_le_of_le _ ud) (natDegree_pow_le_of_le _ td),
    coeff_pow_of_natDegree_le ud,coeff_pow_of_natDegree_le td,uc,tc]
  rw[top]
  exact rank
open ufC
theorem lowHasse16x79 {J e m q:F[X]} (hs:Sparse m) (hz:m.coeff 0=0)
 (eq:J=m*e+q) (bound:q.natDegree<=e.natDegree) (i:ℕ):
 (hasseD i J e).natDegree<=2*e.natDegree:=by
 have lin:∀n:ℕ,m.coeff n≠0->∃j,n=2^j:=by
  intro n nz
  exact hs n (Nat.pos_of_ne_zero (by rintro rfl;exact nz hz)) nz
 have h:=uAAy m J e q 0 i (by simpa using eq)
 simp only[pow_zero,pow_one,mul_one] at h
 rw[h]
 have dq:(hasseDeriv i q).natDegree<=e.natDegree:=(natDegree_hasseDeriv_le _ q).trans bound
 refine(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
 ·exact natDegree_mul_le.trans (by omega)
 ·have de:=natDegree_hasseDeriv_le i e
  exact natDegree_mul_le.trans (by omega)
 refine natDegree_mul_le.trans ?_
 rw[two_mul]
 refine Nat.add_le_add le_rfl ?_
 apply natDegree_sum_le_of_forall_le
 intro k hk
 have v:=u2G m lin k (Finset.mem_Icc.mp hk).1
 have w:=natDegree_hasseDeriv_le (i-k) e
 exact natDegree_mul_le.trans (by omega)
theorem passShift16x79 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 (y<=4*z+4095\/4*z+4097<=y\/y<=4096\/9216<=y\/4096<=d\/25*m<=12*y):=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain⟨j,hj⟩:=usv η high6 0 ne
  exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 by_cases small:y<=4*z+4095
 ·exact Or.inl small
 right
 by_cases high:4*z+4097<=y
 ·exact Or.inl high
 right
 by_cases low:y<=4096
 ·exact Or.inl low
 right
 by_cases big:9216<=y
 ·exact Or.inl big
 right
 have pd:p.natDegree=S.e.natDegree+16:=by omega
 obtain⟨A,q,dq,de⟩:∃A q:F[X],q.natDegree<S.e.natDegree/\q+S.e*A=p:=
   ⟨p/S.e,p%S.e,natDegree_mod_lt p (by omega),EuclideanDomain.mod_add_div _ _⟩
 have da:A.natDegree<=16:=by
  by_cases an:A=0
  ·simp[an]
  have hh:S.e*A=p-q:=by rw[<-de,add_sub_cancel_left]
  have v:=natDegree_sub_le p q
  rw[<-hh,natDegree_mul f.en an] at v
  omega
 let r:=(diff16x79 A).natDegree
 by_cases rp:0<r
 ·right
  obtain⟨rr,a,b,c,nz,eq⟩:=high16x79 A da r rfl rp
  let u:=S.e.coeff S.e.natDegree
  have un:u≠0:=leadingCoeff_ne_zero.mpr f.en
  have nz':u*a≠0\/u*b≠0\/u*c≠0:=by
   rcases nz with h|h|h
   ·exact Or.inl (mul_ne_zero un h)
   ·exact Or.inr (Or.inl (mul_ne_zero un h))
   ·exact Or.inr (Or.inr (mul_ne_zero un h))
  have rank:Test 256 (leaf16x79 (C u*(diff16x79 A).coeff r) (linear η low6) u):=by
   have hh:C u*(diff16x79 A).coeff r=lin16x79 (u*a) (u*b) (u*c) Polynomial.X:=by
    rw[eq];simp only[lin16x79,map_mul];ring
   rw[hh]
   exact rank16x79 η u _ _ _ un nz'
  have cut:=via16x79 f hd A q dq.le de da r rfl rp rr rank
    (46*(S.e.natDegree+r)) ((12*S.U.natDegree)/25) (by omega) (by omega) (by omega)
  have hh:=bound _ cut
  omega
 left
 refine reb 4096 (.inr (.inr rfl)) (by omega) ?_
 let m0:=linear η high6+(A-C (A.coeff 0))
 let q0:=q+C (A.coeff 0)*S.e
 have sm:Sparse m0:=by
  apply sp.add
  intro n hn nz
  rw[coeff_sub,coeff_C,if_neg (by omega),sub_zero] at nz
  rcases peaks16x79 A n hn ((le_natDegree_of_ne_zero nz).trans da) nz with ok|⟨v,vp,_,vl⟩
  ·exact ok
  change v<=r at vl
  omega
 have mz:m0.coeff 0=0:=by simp[m0,coeff_add,coeff_sub,hz]
 have heq:S.J=m0*S.e+q0:=by
  unfold m0 q0
  rw[f.ej,<-de];ring
 have qd:q0.natDegree<=S.e.natDegree:=(natDegree_add_le _ _).trans (max_le dq.le (natDegree_C_mul_le _ _))
 intro i
 have h:=lowHasse16x79 sm mz heq qd i
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB
section
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ubl ubY ucB ubQ ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uShift16x79 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L) (d:ℤ):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let z:ℤ:=B.den.natDegree
  let H:ℤ:=((2^j:ℕ):ℤ)
  (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-k))->k<=d)->min H 2048=64->(y<=4*z+4095\/4*z+4097<=y\/y<=4096\/9216<=y\/4096<=d\/25*(Mass (A.secondG B) U sites)<=12*y):=by
 intro U y z H reb hh
 have hj:j=6:=by
  have hp:((2^j:ℕ):ℤ)=64:=by unfold H at hh;omega
  have h:(2:ℕ)^j=2^6:=by exact_mod_cast hp
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 by_cases big:9216<=y
 ·exact Or.inr (Or.inr (Or.inr (Or.inl big)))
 have ld:(linear emb low6).natDegree=128:=udv emb low6 7 ujt.1 ujt.2
 have hd:(linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
 obtain⟨S,a,f,ej,_,dy,_,dz,bound⟩:=uAHP A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) ld split6
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change Frame S 256 8192 (linear emb high6) (linear emb low6) a at f
 have de:S.e=e:=by
  have dx:=A.u0d B 6 J e gd ed (linear emb low6) (linear emb high6) ld split6
  change U.natDegree=max (128+4*B.den.natDegree) (256*(J+linear emb high6*e).natDegree) at dx
  have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  have eq:linear emb high6*(S.e-e)=J+linear emb high6*e-a:=by
   rw[<-ej,f.ej]
   linear_combination -(linear emb high6*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have hn:linear emb high6≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
  have le:=(natDegree_sub_le (J+linear emb high6*e) a)
  rw[<-eq,natDegree_mul hn (sub_ne_zero.mpr ne),hd] at le
  unfold y at big
  omega
 apply passShift16x79 emb f z y _ d (by unfold z;omega) (by unfold y;omega)
   (fun t ht=>bound t (f.witness ht))
 intro k ok low cap
 apply reb k ok low
 intro i
 change 256*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
 rw[hasseD_map,natDegree_map_eq_of_injective (algebraMap K L).injective,<-ej,<-de]
 exact cap i
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
end
section ProofsAlphaWallHeight6436
section UnitSpecE53
section
namespace ProximityPrize.SubmissionBinaryLower.ube
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open ubf
theorem ubf.uD0k:ValidED47 16 0 (um9 0) ⟨10883,13850,4992,9705,7258,635,1572,0,0,0,29516,64746,32357,0,41⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  norm_num[u6D,uzA] at cost
  clear hsp
  have zlo:16<=H:=by clear*-range;omega
  have vre:e+2*v<=r:=by clear*-hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i<=r-w:=by clear*-hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i<=K:=by clear*-hi hK hv hv1 hv3;omega
  have vw:v-i<=K+w:=by
   clear*-hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by
   clear*-hi hv hv3 src he
   by_cases vv:v=1
   ·have:=hv3 vv;omega
   by_cases ii:i=1
   ·have:=src ii;omega
   omega
  have pos:10883*(K-r+w)<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   linarith
  have neg: -13850*(K-r+w)-7258<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   linarith
  have negE:(K-r+w)%2=0 -> -13850*(K-r+w)<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   intro tm
   have hk:e+2*v-i<=K:=by
    clear*-vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+2*v<=K+w:=by
    clear*-tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h|h|h|h
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear*-eq mod16;lia)
    linarith
   have more:4*(K-r+w)<=-2*H-4:=by clear*-h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  norm_num[u9Y] at hY
  obtain⟨va,residual,rG,re⟩:=u0t qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:16<=H:=by clear*-range;omega
  have hiH:H<=16:=by clear*-range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear*-hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h<;>
    linarith
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Near,um9] at hN
  obtain⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain⟨hre,hir,hrv,hw1⟩:=u2X qn50 src hs3 hv3
  clear qn50
  have lo:16<=H:=by clear*-range;omega
  have hiH:H<=16:=by clear*-range;omega
  have hf:0<=10883*K+13850*r-4992*w-7258*e-29516*v+64746*i-32357*b:=by
   clear*-hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r<=1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     lia
    omega
   by_cases odd:e=1
   ·have ge:3<=r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
   ·have wr:3*w<=2*r+3*i-4*v-b:=by linarith
    have ve:i+v<=e:=by
     have vp:=hv3.2
     clear*-hi hv he vp src
     by_cases h:v=1
     ·have:=vp h;omega
     by_cases h:i=1
     ·have:=src h;omega
     omega
    have rh:H<=2*(r+i):=by
     rcases hM with hm|hm
     ·linarith
     ·linarith
    have ev:H+2*e<=2*r+4*i:=by
     obtain⟨l,hl⟩:=hv3.1
     clear*-hl hp rh he hi
     lia
    linarith
   ·linarith
  ·have hY:=hY0 (by clear*-h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear*-h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Main,um9] at hmt ht
  have rlo:16<=H:=by clear*-range;omega
  have rhi:H<=16:=by clear*-range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=u0u qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0<=487296*s+509388*a+16383*H-435480*e+178224*v+2422872*i-1454124*b:=by
   clear*-he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    lia
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>lia
  unfold s at cutU
  have cutW:0<=-571500*a+487296*y+59535*H-261288*e-1062576*v+2330856*i-1164852*b:=by
   clear*-he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    lia
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>lia
  unfold y at cutW
  have cutY:0<=2697*a+26801*y+1984*H-43548*e-46500*v+290529*i-161493*b:=by
   clear*-he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    lia
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>lia
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear*-hp hwr h range u
     lia
    have cutUM3:0<=487296*s+509388*a-2373*H-435480*e+178224*v+2422872*i-1454124*b:=by
     clear*-he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      lia
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold s at cutUM3
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear*-hp hwr h range u
     lia
    have cutUM5:0<=487296*s+509388*a-59859*H-435480*e+178224*v+2422872*i-1454124*b:=by
     clear*-he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·linarith
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+32)%3=0:=by clear*-yi h range;omega
     have cutWM1:0<=-571500*a+487296*y-12735*H-261288*e-1062576*v+2330856*i-1164852*b:=by
      clear*-he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
      clear_value y
      by_cases vv:v=1
      ·have:=va vv
       lia
      by_cases ii:i=1
      ·by_cases bb:b=1<;>first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>lia
     unfold y at cutWM1
     linarith
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·have modH:(y+64)%3=0:=by clear*-yi h range;omega
    have cutWM2:0<=-571500*a+487296*y-10359*H-261288*e-1062576*v+2330856*i-1164852*b:=by
     clear*-he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
     clear_value y
     by_cases vv:v=1
     ·have:=va vv
      lia
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>lia
    unfold y at cutWM2
    linarith
  ·have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   by_cases lg:G<=5*H
   all_goals linarith
end
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open ubf
theorem ubf.uD0j:Valid43 16 u1i ⟨12380,12380,2893,11800,8852,6489,1012,0,0,3120,29516,64774,32357,0,520⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[ubf.Zero,u1i,zero_mul] at cost
  clear hsp
  have zlo:16<=H:=by clear*-range;omega
  have vre:e+2*v<=r:=by clear*-hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i<=r-w:=by clear*-hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i<=K:=by clear*-hi hK hv hv1 hv3;omega
  have vw:v-i<=K+w:=by
   clear*-hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by
   clear*-hi hv hv3 src he
   by_cases vv:v=1
   ·have:=hv3 vv;omega
   by_cases ii:i=1
   ·have:=src ii;omega
   omega
  have pos:12380*(K-r+w)<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   linarith
  have neg: -12380*(K-r+w)-8852<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   linarith
  have negE:(K-r+w)%2=0 -> -12380*(K-r+w)<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   intro tm
   have hk:e+2*v-i<=K:=by
    clear*-vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+2*v<=K+w:=by
    clear*-tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h|h|h|h|h|h
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·have bg:=negE (by clear*-h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear*-eq mod16;omega)
    linarith
   have more:4*(K-r+w)<=-2*H-4:=by clear*-h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[u1i,zero_mul,add_zero] at hY
  obtain⟨va,residual,rG,re⟩:=u0t qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:16<=H:=by clear*-range;omega
  have hiH:H<=16:=by clear*-range;omega
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Near,u1i] at hN
  obtain⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain⟨hre,hir,hrv,hw1⟩:=u2X qn50 src hs3 hv3
  clear qn50
  have lo:16<=H:=by clear*-range;omega
  have hiH:H<=16:=by clear*-range;omega
  have hf:0<=12380*K+12380*r-2893*w-8852*e-29516*v+64774*i-32357*b:=by
   clear*-hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r<=1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     lia
    omega
   by_cases odd:e=1
   ·have ge:3<=r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
   ·have wr:3*w<=2*r+3*i-4*v-b:=by linarith
    have ve:i+v<=e:=by
     have vp:=hv3.2
     clear*-hi hv he vp src
     by_cases h:v=1
     ·have:=vp h;omega
     by_cases h:i=1
     ·have:=src h;omega
     omega
    have rh:H<=2*(r+i):=by
     rcases hM with hm|hm
     ·linarith
     ·linarith
    have ev:H+2*e<=2*r+4*i:=by
     obtain⟨l,hl⟩:=hv3.1
     clear*-hl hp rh he hi
     omega
    linarith
   ·linarith
  ·have hY:=hY0 (by clear*-h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear*-h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[ufo] at range
  simp only[Main,u1i] at hmt ht
  have rlo:16<=H:=by clear*-range;omega
  have rhi:H<=16:=by clear*-range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=u0u qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0<=480396*s+524808*a+39198*H-531120*e+150624*v+2445252*i-1461024*b:=by
   clear*-he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    lia
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>lia
  unfold s at cutU
  have cutW:0<=-549828*a+480396*y+67524*H-318672*e-1062576*v+2331864*i-1164852*b:=by
   clear*-he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    lia
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>lia
  unfold y at cutW
  have cutY:0<=19782*a+18166*y+157568*H-53112*e-28536*v+277224*i-157002*b:=by
   clear*-he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    lia
   by_cases ii:i=1
   ·by_cases bb:b=1<;>first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
   by_cases ee:e=1<;>lia
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear*-hp hwr h range u
     lia
    have cutUM5:0<=480396*s+524808*a-53994*H-531120*e+150624*v+2445252*i-1461024*b:=by
     clear*-he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases uy9 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·have modH:(y+32)%3=0:=by clear*-yi h range;omega
    have cutWM1:0<=-549828*a+480396*y-7464*H-318672*e-1062576*v+2331864*i-1164852*b:=by
     clear*-he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
     clear_value y
     by_cases vv:v=1
     ·have:=va vv
      lia
     by_cases ii:i=1
     ·by_cases bb:b=1<;>first | lia | (rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega)
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>lia
    unfold y at cutWM1
    linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   by_cases lg:G<=5*H
   all_goals linarith
end
end ProximityPrize.SubmissionBinaryLower.ube
end
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 3600000
set_option maxRecDepth 5400
theorem uBU5 (t:Window) (k:FifthJet.Trial)
  (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ)
  (db dt back:ℤ) (dbn:0<=db) (dtn:0<=dt)
  (hk:2*K=degK)
  (hc:4*c<=4*zDen+degY)
  (hl:Λ <=-H)
  (hx:4*xT<=8*zDen+degY)
  (hi:low<=nLow)
  (hs41:2*S<=k.umu zDen (degY-4*zDen) (8*zDen+2*degK-4*degU-4*degR))
  (skip41:k=.skip->7895779840+11028*zDen+5211*degY+29360*nThree<=5360*degK+14000*degU+7120*degR+29200*nLow)
  (range:t.bound H)
  (minY:4*zDen+2*H<=degY)
  (caps:ucG.Caps47 H zDen degY joint)
  (a0 S2:ℤ)
  (pair:a0=0\/(a0=(if H=64 then 2 else 3)/\S2<=S-H))
  (allD:k=.psi -> ∀ (a t':ℤ) (P:Weight) (Q:ℤ),0<=Q->a=a0 ->
   ufo t' H->(t'= -512->zDen=0)->P.V=0 ->
   ValidD50 t' a (um9 a) P Q->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B->0<=P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db)
    (524288+zDen) degY c Λ xT V zDen nThree low nOne joint ((14-a)*S+a*S2)+Q*back)
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0<=Q->ufo t' H->(t'= -512->zDen=0)->P.V=0 ->
   ValidE50 t' (u8t k) P Q->0<=P.A/\0<=P.B/\P.C+4*Q<=P.B->0<=P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back) (a65:ℚ)
  (credits65:H=16->k≠.skip->(k=.aux->u7d degR zDen degK degU degY nLow nOne nThree)/\(k=.psi->u7e degR zDen degK degU degY nLow nOne nThree a65)):
  (DirectCaps70 degR zDen degK degU degY nLow nOne nThree a65\/H=16/\k=.psi)\/(32<=H/\k≠.skip):=by
 have hH:16<=H:=by
  clear*-range
  cases t<;>simp only[Window.bound] at range<;>omega
 have hzeta:4*zDen+32<=degY:=by linarith only[hH,minY]
 by_cases ks:k=.skip
 ·exact .inl (.inl (.skip (by exact_mod_cast hzeta) (by exact_mod_cast skip41 ks)))
 by_cases hh:H=16
 ·cases k
  ·rcases pair with hα | ⟨hα,hs2⟩
   ·have paid:=allD rfl 0 16 ⟨10883,13850,4992,9705,7258,635,1572,0,0,0,29516,64746,32357,0,41⟩ 0 (by decide) hα.symm (by simpa [ufo] using hh) (fun h=>by omega) rfl uD0k.fee50 (by decide)
    simp only[Weight.score] at paid
    simp only[FifthJet.Trial.umu] at hs41
    obtain cut|cut:=le_total (8*zDen+2*degK-4*degU-4*degR) 0
    ·rw[max_eq_left cut] at hs41
     have am:30821943552+47064*zDen+22657*degY+118064*nThree+129428*nOne<=21766*degK+55400*degU+19968*degR+258984*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl (.inr ⟨hh,rfl⟩)
    ·rw[max_eq_right cut] at hs41
     have am:30821943552+28696*zDen+22657*degY+118064*nThree+129428*nOne<=26358*degK+46216*degU+10784*degR+258984*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl (.inr ⟨hh,rfl⟩)
   ·rcases caps.level16_64 hh with further | further
    ·have paid:=allD rfl 3 16 ⟨35617,43779,23175,21120,79396,1570,2109,0,0,0,95461,100000,0,0,151⟩ 0 (by decide) (by clear*-hh hα;split at hα<;>omega) (by simpa [ufo] using hh) (fun h=>by omega) rfl uD0o.fee50 (by decide)
     simp only[Weight.score] at paid
     simp only[FifthJet.Trial.umu] at hs41
     obtain cut|cut:=le_total (8*zDen+2*degK-4*degU-4*degR) 0
     ·rw[max_eq_left cut] at hs41
      have am:46446755904+68538*zDen+147437*degY+190922*nThree<=35617*degK+87558*degU+46350*degR+200000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
     ·rw[max_eq_right cut] at hs41
      have am:46446755904+34714*zDen+147437*degY+190922*nThree<=44073*degK+70646*degU+29438*degR+200000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
    ·have paid:=allD rfl 3 16 ⟨15272,17768,10804,8839,10427,2768,803,0,0,0,39720,40000,0,3463,67⟩ 0 (by decide) (by clear*-hh hα;split at hα<;>omega) (by simpa [ufo] using hh) (fun h=>by omega) rfl uD0i.fee50 (by decide)
     simp only[Weight.score] at paid
     simp only[FifthJet.Trial.umu] at hs41
     obtain cut|cut:=le_total (8*zDen+2*degK-4*degU-4*degR) 0
     ·rw[max_eq_left cut] at hs41
      have am:1970069770240+2519616*zDen+1186859*degY+7626240*nThree<=1466112*degK+3411456*degU+2074368*degR+7680000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
     ·rw[max_eq_right cut] at hs41
      have am:1970069770240+1078848*zDen+1186859*degY+7626240*nThree<=1826304*degK+2691072*degU+1353984*degR+7680000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl (.inr ⟨hh,rfl⟩)
  ·have paid:=all 16 ⟨12380,12380,2893,11800,8852,6489,1012,0,0,3120,29516,64774,32357,0,520⟩ 0 (by decide) (by simpa [ufo] using hh) (fun h=>by omega) rfl uD0j.fee50 (by decide)
   simp only[Weight.score] at paid
   simp only[FifthJet.Trial.umu] at hs41
   have am:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne<=24760*degK+49520*degU+11572*degR+259096*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
   exact .inl (.inl (.aux16m0 (by exact_mod_cast hzeta) (by exact_mod_cast am) ((credits65 hh ks).1 rfl)))
  ·exact(ks rfl).elim
 have h32:32<=H:=by
  clear*-range hh
  cases t<;>simp only[Window.bound] at range<;>omega
 exact .inr ⟨h32,ks⟩
def uj5:FifthJet.Trial->Mode53
 | .psi => .p
 | .aux => .a
 | .skip => .a
theorem reducedCash79 (sel:FifthJet.Trial) (H z y j d S delta:ℤ)
    (pay:2*S<=sel.umu z (if H=256/\y-4*z=512/\z=0 then 0 else y-4*z-d) delta)
    (save:2*H<=d) (cc:min H 2048=64->ucG.umB.Cases z y j d)
    (cc16:min H 2048=64->(y<=4*z+4095\/4*z+4097<=y\/y<=4096\/9216<=y\/4096<=d\/25*j<=12*y))
    (lev:min H 2048=64) (mode:uj5 sel=.p) (neg:delta<0):
    ReducedCash79 z y j S:=by
  have hp:sel=.psi:=by cases sel<;>first | rfl | cases mode
  have hh:H=64:=by omega
  rw[hp,if_neg (by omega)] at pay
  simp only[FifthJet.Trial.umu,max_eq_left neg.le] at pay
  refine⟨d,⟨?_,?_⟩,?_,?_⟩
  ·exact_mod_cast (show 128<=d by omega)
  ·exact_mod_cast cc16 lev
  ·exact_mod_cast (show 2*S+5*d<=28*z+5*(y-4*z) by omega)
  ·have tc:=cc lev
   unfold ucG.umB.Cases at tc
   unfold Cuts72
   exact_mod_cast tc
theorem cash128x79 (sel:FifthJet.Trial) (H z y d S delta:ℤ)
  (pay:2*S<=sel.umu z (if H=256/\y-4*z=512/\z=0 then 0 else y-4*z-d) delta)
  (save:2*H<=d) (lev:min H 2048=128) (mode:uj5 sel=.p) (neg:delta<0):
  2*S+1280<=28*z+5*(y-4*z):=by
 have hp:sel=.psi:=by cases sel<;>first | rfl | cases mode
 have hh:H=128:=by omega
 rw[hp,if_neg (by omega)] at pay
 simp only[FifthJet.Trial.umu,max_eq_left neg.le] at pay
 omega
theorem cash256x79 (sel:FifthJet.Trial) (H z y d S delta:ℤ)
  (pay:2*S<=sel.umu z (if H=256/\y-4*z=512/\z=0 then 0 else y-4*z-d) delta)
  (save:2*H<=d) (ok:sel≠.skip) (lev:min H 2048=256) (mode:uj5 sel=.a):
  2*S+2560<=36*z+5*(y-4*z):=by
 have hp:sel=.aux:=by cases sel<;>first | rfl | exact(ok rfl).elim | cases mode
 have hh:H=256:=by omega
 rw[hp] at pay
 simp only[FifthJet.Trial.umu] at pay
 split at pay<;>omega
theorem debt462x79 (sel:FifthJet.Trial) (H z y d S delta:ℤ)
  (pay:2*S<=sel.umu z (if H=256/\y-4*z=512/\z=0 then 0 else y-4*z-d) delta)
  (save:2*H<=d) (lev:min H 2048=256) (mode:uj5 sel=.p) (neg:delta<0):
  2*S+2560<=28*z+5*(y-4*z):=by
 have hp:sel=.psi:=by cases sel<;>first | rfl | cases mode
 have hh:H=256:=by omega
 rw[hp] at pay
 simp only[FifthJet.Trial.umu,max_eq_left neg.le] at pay
 split at pay<;>omega
theorem debt78 (sel:FifthJet.Trial) (H z y j d S delta:ℤ)
  (pay:2*S<=sel.umu z (if H=256/\y-4*z=512/\z=0 then 0 else y-4*z-d) delta)
  (cap:64*j<=262144+17*y\/7168<=d) (lev:min H 2048=32)
  (mode78:uj5 sel=.p) (neg:delta<0):
  64*j<=262144+17*y\/2*S+20480<=28*z+5*(y-4*z):=by
 rcases cap with cap|save78
 ·exact Or.inl cap
 right
 have hp:sel=.psi:=by cases sel<;>first | rfl | cases mode78
 have hh:H=32:=by omega
 rw [hp,if_neg (by omega)] at pay
 simp only [FifthJet.Trial.umu,max_eq_left neg.le] at pay
 omega
theorem uj5.ne (k:FifthJet.Trial):uj5 k≠.even:=by cases k<;>decide
theorem uj5.ng (k:FifthJet.Trial):uj5 k≠.g:=by cases k<;>decide
theorem uj5.nf (k:FifthJet.Trial):uj5 k≠.f:=by cases k<;>decide
theorem uj5.bare (k:FifthJet.Trial) (b:ℤ):(uj5 k).bare b=0:=by cases k<;>rfl
variable {m b ν y z:ℤ}
private theorem uDAd (h:FifthJet.Trial.uny .psi m b ν y)
  (pole:m=0->0< z->min 0 b<=y):Info uAWZ m b ν y z:=by
 have x:=psiInfo h.1 pole
 exact⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,
  fun a b=>(h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a=>(h.2.1 rfl a).2,x.m4,x.m5,
  fun a b=>⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b=>(h.2.2.1 rfl a b).2⟩
private theorem uBUJ (h:FifthJet.Trial.uny .aux m b ν y):
  Info u1i m b ν y z:=by
 have x:=auxInfo (z:=z) h.1
 exact⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
theorem uj5.read {k:FifthJet.Trial} {H G:ℤ} (ks:k≠.skip)
  (w:FifthJet.Trial.uny k (G/H) b ν y)
  (pole:k=.psi->G/H=0->0<z->min 0 b<=y) :
  (uj5 k).book H G z b ν y:=by
 cases k with
 | psi=>exact uDAd w (pole rfl)
 | aux=>exact uBUJ w
 | skip=>exact(ks rfl).elim
theorem uj5.fee {k:FifthJet.Trial} {S z y Δ:ℤ} (ks:k≠.skip)
  (h:2*S<=k.umu z (y-4*z) Δ):
  Fee53 (uj5 k) z y Δ S:=by
 cases k with
 | psi=>simp only[Fee53,uj5,FifthJet.Trial.umu] at h ⊢;exact_mod_cast h
 | aux=>simp only[Fee53,uj5,FifthJet.Trial.umu] at h ⊢;exact_mod_cast h
 | skip=>exact(ks rfl).elim
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitSpecE53
section UnitPEMoveE48
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem upl {H G c:ℤ} (hH:16<=H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H<=G):4*H<=c:=by
 obtain⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4<=m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4<=m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem upj {H b t:ℤ} (hH:16<=H) (ht:H*b=4*t)
  (le:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases hb:b<=14
 ·left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
namespace ubf
variable {m b ν y z:ℤ}
private theorem uAWY (h:FifthJet.Trial.uny .psi m b ν y)
  (pole:m=0->0< z->min 0 b<=y):Info uAWZ m b ν y z:=by
 have x:=psiInfo h.1 pole
 exact⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,
  fun a b=>(h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a=>(h.2.1 rfl a).2,x.m4,x.m5,
  fun a b=>⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b=>(h.2.2.1 rfl a b).2⟩
private theorem uAR4 (h:FifthJet.Trial.uny .aux m b ν y):
  Info u1i m b ν y z:=by
 have x:=auxInfo (z:=z) h.1
 exact⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
end ubf
theorem uwW.uBTt {db dt:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (a48:uwW db dt kind n) (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (branch:FifthJet.Branch) (V:ℤ)
  (k:FifthJet.Trial) (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0<=Q) (val:ValidE50 t (u8t k) P Q)
  (plus:0<=P.A/\0<=P.B/\P.C+4*Q<=P.B) (bcz:kind=.zero->bc=0)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (hsp:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  (G=0->b=-1 -> -1<=h) ->
  FifthJet.Local branch (G/H) b 0 (Λ/H) V ->
  (0<n.secondDenominator->0<=V) ->
  FifthJet.Trial.uny k (G/H) b 0 S ->
  (k=.psi->G/H=0->0< n.secondDenominator->min 0 b<=S) ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    FifthJet.Local branch (G/H) b ν (Λ/H) V/\FifthJet.Trial.uny k (G/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ ->
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt<=3*ρ ->
  0<=P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r₀ w₀ δ v G K₀ e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp old pole fresh strong hnear ρ qn qh bo
 rcases a48 with ⟨rfl,rfl⟩|⟨rfl,raw⟩|⟨rfl,d,B,m,htd,raw⟩
 ·simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  exact ubf.uBTs pr j hj b Λ h c t bc branch V k S P pzero Q qp val range bc0 bci so hsp hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp old pole fresh strong hnear ρ qn ⟨qh,fun _ rise=>by
   unfold urP at bo
   rw[if_pos (by omega)] at bo
   exact bo⟩
 ·let spec:=u8t k
  let τ:=S
  have step (ν:ℤ) (_:FifthJet.Local branch (G/H) b ν (Λ/H) V)
    (w0:FifthJet.Trial.uny k (G/H) b ν S):Info spec (G/H) b ν τ n.secondDenominator:=by
   unfold spec τ
   cases k with
   | psi=>exact uAWY w0 (strong rfl)
   | aux=>exact uAR4 w0
   | skip=>exact skipInfo w0.1
  have lp:=step 0 old fresh
  obtain⟨dK,dr,dw,de⟩:=raw.paid pr
  change K₀-2*db=_ at dK
  change r₀-db=_ at dr
  change w₀+db=_ at dw
  change e=0 at de
  have d0:δ=0:=raw.low
  have v0:v=0:=raw.three
  have g0:G=0:=raw.noG
  have i0:bc=0:=by change bc<=δ at bci;omega
  have h0:=hh0 g0
  rw[g0] at lp hc
  rw[dK,dr,dw,g0,de,d0,v0,i0]
  have hzd:=pr.second_denominator_nonneg
  obtain⟨hH,h16,_,_⟩:=H_properties j hj
  change 16<=H at hH
  change 16∣H at h16
  have c0:c=0:=by simpa using hc
  have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
  have q:Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
   ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩
  have zz:=zeroCost (0-0+0) hH hzd hzdiv
   (by linarith only[hb,dK,dr,dw]) hL0 h0 (hp g0) lp
  have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
   (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
   (by decide) (by decide) zz 0 (by decide) (by norm_num)
  simp only[Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only[v,mul_nonneg qp qn]
 subst dt
 simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
 let r:=r₀-3*d+d%2
 let w:=w₀-d+d%2
 let K:=K₀-2*d
 let a:=n.leading-4*d+2*(d%2)
 have sh:=raw.normalize pr
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w
  linarith only[hb]
 obtain⟨τρ,qn',qh',le⟩:=uAlp K r₀ w₀ δ d Q P.B P.C ρ
  (by have:=raw.pos;omega) plus.2.2 qn qh bo
 suffices hh:0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh
  unfold Weight.score
  linarith only[le,hh]
 let spec:=u8t k
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 have step (ν:ℤ) (_:FifthJet.Local branch (G/H) b ν (Λ/H) V)
   (w0:FifthJet.Trial.uny k (G/H) b ν S):Info spec (G/H) b ν τ n.secondDenominator:=by
  unfold spec τ
  cases k with
  | psi=>exact uAWY w0 (strong rfl)
  | aux=>exact uAR4 w0
  | skip=>exact skipInfo w0.1
 have lp:=step 0 old fresh
 obtain⟨hH,h16,_,_⟩:=H_properties j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have⟨hr0,hK,hs⟩:=sh.basic pr.second_numerator_nonneg
 have he:e=0\/e=1:=pr.second_source_simple
 have hi:δ=0\/δ=1:=sh.low
 have hi':0<=δ:=by omega
 have hz:0<=n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:Point6435 K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,hi',by clear*-v0 hi;omega,hr0,sh.lead,hK,hs,
   fun h=>(v1 h).elim,fun _=>by have par:=sh.parity;clear*-par he hr0;omega,sh.parity⟩
 have so':4*v-3*δ+bc<=2*K-w:=raw.so pr bc bci bcz
 rcases hGcase with h0|hg
 ·obtain⟨hw,gap,hn⟩:=sh.atZero h0
  rw[h0] at q lp ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zeroCost (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hp h0) lp
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp mod16 hw gap hn (fun h=>(v1 h).elim) zz τρ qn' qh'
 have gp:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear*-h gp<;>omega
 have hgh:H<=G:=by clear*-hH hg;omega
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact hgh)
 have hm:=upk hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have ve44:v=1->e=1:=fun h=>(v1 h).elim
 have far:w<=r->(2*G-δ<=r\/2*G+a<=w+r) ->
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py
   (farCost hH (by linarith only[hb,zz]) lp)
 by_cases hcG:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨h2g,hw⟩:=sh.atFar gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp qn')
 have hLs:=(ukb pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 ·have eq:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at hnear
  obtain⟨hb0,ν,hν,hMin,hΛ,hx,hx4,one,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact sh.atNear gp (lt_of_not_ge hcG) hkw
  have hwit:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=sh.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,pr.first_denominator_nonneg,sh.pay,hMin]
  have hhL:0<=Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear*-hs' hH;omega,by clear*-hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (step ν one two) hb0 hν hwit hΛ hx hx4
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=>(v1 h).elim⟩ hhL hhX nw) (mul_nonneg qp qn')
 by_cases hw:w<=r
 ·exact add_nonneg (far hw (Or.inr (by clear*-hLf;lia))) (mul_nonneg qp qn')
 obtain⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0<=K-r+w:=by clear*-hw' hK hi;omega
  have tm:=uve hH ht hL0 hh4
  have m2:2*H<=G->spec.rest*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr mg
   have bt:0<=b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  exact val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH ht le⟩) id)
   (fun hq=>mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) τρ qn' qh'.1
end ProximityPrize.SubmissionBinaryLower.ube
end UnitPEMoveE48
section UnitAlphaWallHeight6436
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "SL48" => Finset.subset_union_left
local notation "SR48" => Finset.subset_union_right
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] uhB ujD Ndom
theorem uCau
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:um0 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<535573)
  (cap:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:ubf.Window) (range:t.bound ((2^j:ℕ):ℤ))
  (tnsp:t≠.sp)
  (hrange:t=.h512->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ))
  (zeros45:FifthJet.Trial.uADh (J.map jK) (e.map jK) root) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (udG p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  ((DirectCaps70 degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) \/
    ubf.AuxNear76 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree) \/
   ubf.uiR .p 16 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B) (heavy79 D cut pole T₀)) \/
  ubf.uADF (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B) (heavy79 D cut pole T₀):=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=hasseR JL eL P Q
 let log:=rationalDerivative root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJnL:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz=>hdr (by
  rw[hz,<- map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz=>hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,rootPlus⟩:=utr root rn
 obtain⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 have hHpos:0<H:=by unfold H;positivity
 have henL:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[<- Polynomial.map_mul,derivative_map]
  exact(Polynomial.map_ne_zero_iff hjK).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain⟨kind,atSite⟩:=ujT D cap x
  obtain⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have hg:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap B.den))=_
   rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
  rw[hx,mul_one] at hg
  have nz:(data.pointNumbers x m).secondNumerator≠0:=by rw[hg];exact hHpos.ne'
  have h0:(data.pointNumbers x m).secondDenominator=0:=by
   exact pr.coprime_second.resolve_left nz
  rw[h0] at he
  exact(mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
 have denL:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[dPow,natDegree_pow,natDegree_map_eq_of_injective hjK,Nat.cast_mul]
 have minY43:2*2^j+4*B.den.natDegree<=(alphaY (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.uAA8 B bn width j J e gPow dPow
  obtain⟨low,high,ld,_,split⟩:=uABM j hj
  have deg:=A.u0d B j J e gPow dPow low high ld split
  rw[deg]
  exact le_max_left _ _
 have minY:4*B.den.natDegree<=(alphaY (C A.eta) B.num B.den).natDegree :=
  (Nat.le_add_left _ _).trans minY43
 let Y41:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Y41n:0<=Y41:=by clear*-minY Y41;unfold Y41;omega
 have capsL (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ) <=
   8*(B.den.natDegree:ℤ)+Y41:=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (uBFi A B j J e gPow dPow i minY)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have hdeg39:eL.natDegree<=JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective hjK,natDegree_map_eq_of_injective hjK]
  have dg:=(A.uln B bn width).2
  rw[gPow,dPow,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2^j)
  clear*-dg
  omega
 have tight72 (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ) <=
   8*(B.den.natDegree:ℤ)+(Y41-2*H):=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (uBFj A B j J e gPow dPow i minY43)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 obtain⟨d78,dn78,yn78,cost78,top64x79,floor79,top78⟩:=ubf.uCrW (fun i=>4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ))
    ((alphaY (C A.eta) B.num B.den).natDegree:ℤ) (B.den.natDegree:ℤ) (2*H)
    (by clear*-hHpos;omega) (by unfold H;clear*-minY43;omega)
    (fun i=>by simpa only[add_sub_assoc,Y41] using tight72 i)
 let YE:=if H=256/\Y41=512/\(B.den.natDegree:ℤ)=0 then 0 else Y41-d78
 have ye:0<=YE/\YE<=Y41:=by
  change 0<=Y41-d78 at yn78
  clear*-YE Y41n dn78 yn78
  unfold YE
  split<;>omega
 have capE (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ) <=
   8*(B.den.natDegree:ℤ)+YE:=by
  have d:=capsL i
  unfold YE
  split
  ·next eq =>
   rw[eq.1,eq.2.1,eq.2.2] at d
   rw[eq.1,eq.2.2]
   clear*-d
   omega
  exact cost78 i
 obtain⟨mode,jet,jetNZ,jetCap0,jetLocal,sel,W,Wn,capW0,atW,seven,V70,cert70,R2,R2nz,cap20,at2⟩ :=
  FifthJet.Trial.uCZw JL eL hJnL henL dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   YE hHpos denL ye.1 capE hdeg39 zeros45
 let Wd:=if rationalDerivative W=0 then W else rationalDerivative W
 let a0:ℤ:=if rationalDerivative W=0 then 0 else if H=64 then 2 else 3
 have rate:ubf.Rate47 a0:=by
  unfold a0 ubf.Rate47
  split_ifs<;>decide
 have pair:a0=0\/(a0=(if H=64 then 2 else 3)/\H*spatialDegree Wd<=H*spatialDegree W-H):=by
  unfold a0 Wd
  by_cases hz:rationalDerivative W=0
  ·exact .inl (if_pos hz)
  rw[if_neg hz,if_neg hz]
  exact .inr ⟨rfl,by nlinarith only[hHpos,ujh W hz]⟩
 have jetCap:H*spatialDegree jet<=FifthJet.Price mode (B.den.natDegree:ℤ)
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine jetCap0.trans ?_
  clear*-mode Y41 ye
  unfold Y41 at ye
  cases mode<;>simp only[FifthJet.Price]<;>omega
 have cap2:4*H*spatialDegree R2<=3*(8*(B.den.natDegree:ℤ)+
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine cap20.trans ?_
  clear*-Y41 ye
  unfold Y41 at ye
  omega
 let dp:=ext (planeMap pole)
 let dc:=ext (planeMap cut)
 let ds:=ext (planeMap T₀)
 let lead:=planeMap (D.gj 2)
 let sites:Finset L:=((((((terminalSupport dp∪(terminalSupport (ext lead)∪((D.gj 2).map jK).roots.toFinset))∪terminalSupport dc)∪terminalSupport ds)∪(terminalSupport Wd∪terminalSupport V70))∪((terminalSupport W∪terminalSupport zV)∪(terminalSupport gV∪terminalSupport rV)))∪(((terminalSupport kV∪terminalSupport dV)∪(terminalSupport yV∪terminalSupport log))∪((terminalSupport Rexpr∪terminalSupport root)∪(uil D∪(terminalSupport jet∪ui8 D)))))
 have hsub_ds:terminalSupport ds⊆sites:=((((SR48).trans SL48).trans SL48).trans SL48)
 have hdS:spatialDegree ds=(T₀.natDegree:ℤ):=by
  unfold ds
  rw[uec _ _ (nzK _ tn),spatialDegree_algebraMap]
 have hsub_dp:terminalSupport dp⊆sites:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have hdP:spatialDegree dp=(pole.natDegree:ℤ):=by
  unfold dp
  rw[uec _ _ (nzK _ pn),spatialDegree_algebraMap]
 have hsub_dc:terminalSupport dc⊆sites:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdC:spatialDegree dc=(cut.natDegree:ℤ):=by
  unfold dc
  rw[uec _ _ (nzK _ cn),spatialDegree_algebraMap]
 have hsub_Wd:terminalSupport Wd⊆sites:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have hsub_V70:terminalSupport V70⊆sites:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have hsub_W:terminalSupport W⊆sites:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have hsub_z:terminalSupport zV⊆sites:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have hsub_g:terminalSupport gV⊆sites:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have hsub_r:terminalSupport rV⊆sites:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have hsub_k:terminalSupport kV⊆sites:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have hsub_d:terminalSupport dV⊆sites:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have hsub_y:terminalSupport yV⊆sites:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have hsub_log:terminalSupport log⊆sites:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have hsub_R:terminalSupport Rexpr⊆sites:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have hsub_root:terminalSupport root⊆sites:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have hsub_th:uil D⊆sites:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have hsub_jet:terminalSupport jet⊆sites:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have hsub_one:ui8 D⊆sites:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:terminalSupport (ext lead)⊆sites:=by intro x hx;simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj];omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (nzK _ D.ucc)]
  exact spatialDegree_algebraMap _
 have hpoint:∀ x∈sites,
   (sel=.aux->H=16 -> ∀d':ubf.Line53,ubf.SoloRules70 16 d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x V70)
     (if 0<ord x gV then ord x yV else 0)) /\
   ((((sel≠.skip -> ∀(p':ℤ) (d':ubf.Line53),ubf.ubJ p' H->ubf.ub6 (ubf.uj5 sel) p' d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x W)
     (if 0<ord x gV then ord x yV else 0)) /\
    (sel≠.skip -> ∀(p':ℤ) (d':ubf.Line53) (c79:ℤ),ubf.ubJ p' H->ubf.ub79 (ubf.uj5 sel) p' d' c79 ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x W)
     (if 0<ord x gV then ord x yV else 0)+c79*ubf.bonus79 (uem D x) (uhB D cut pole x) (2*ord x ds))) /\
   (sel≠.skip -> ∀(p':ℤ) (d':ubf.Line53) (u73:ℤ),ubf.ubJ p' H->0<=d'.n->0<=d'.p->0<=d'.l->ubf.RulesSp73 (ubf.uj5 sel) p' d' u73 ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x W)
     (if 0<ord x gV then ord x yV else 0)+u73*ucl.upo A B x)) /\
   (sel≠.skip -> ∀(p':ℤ) (d':ubf.Line53),ubf.ubJ p' H->ubf.u9U (ubf.uj5 sel) p' d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) ((uhB D cut pole x:ℤ)+25*max (2*ord x ds-2) 0)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x W)
     (if 0<ord x gV then ord x yV else 0))) /\
   (∀ (t':ℤ) (P':ubf.Weight) (Q':ℤ),0<=Q'->ubf.ufo t' H->(t'= -512->(B.den.natDegree:ℤ)=0) ->
    P'.V=0->ubf.ValidE50 t' (ubf.u8t sel) P' Q'->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B ->
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (udQ D x)
    (ucY D x) (uem D x) (if 0< ord x gV then ord x yV else 0) (H*ord x W)+Q'*(uhB D cut pole x:ℤ)) /\
   (sel=.psi -> ∀ (t':ℤ) (P':ubf.Weight) (Q':ℤ),0<=Q'->ubf.ufo t' H->(t'= -512->(B.den.natDegree:ℤ)=0) ->
    P'.V=0->ubf.ValidD50 t' a0 (ubf.um9 a0) P' Q'->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B ->
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (udQ D x)
    (ucY D x) (uem D x) (if 0< ord x gV then ord x yV else 0)
     (H*((14-a0)*ord x W+a0*ord x Wd))+Q'*(uhB D cut pole x:ℤ)) /\
   (sel=.skip->0<=pay60 (ord x kV) (2*ord x dV+ord x yV) (ord x gV-ord x rV)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Rexpr-|ord x root|)) (udQ D x) (ucY D x)):=by
  intro x _
  obtain⟨kind,atSite⟩:=ujT D cap x
  obtain⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain⟨_,hδ_eq,hv_eq⟩:=atSite.site_values
  rw[hδ_eq,hv_eq]
  have hpowG:=uk9 j J Jn x
  have hpowE:=uk9 j e en x
  dsimp only at hpowG hpowE
  rw[<- gPow] at hpowG
  rw[<- dPow] at hpowE
  have hGdiv:H∣(data.pointNumbers x m).secondNumerator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.pointNumbers x m).secondDenominator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:uf0 j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hGdiv':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have hlog_bounds:=uAUJ x hPn hQn hcopPQ hWn
  have hΛ_lo:-H<=H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=hlog_bounds.1;nlinarith only[h1,hHpos]
  have hΛ_ev:ord x root % 2=0->0<=H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=hlog_bounds.2 (by rwa [<- hord_root x]);nlinarith only[h2,hHpos]
  have hh_lo:-2<=ord x Rexpr - |ord x root|:=by
   rw[hord_root x];exact uAFp x hJnL hPn hQn hcopPQ hRn
  have hJmult:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have hh_unit:(data.pointNumbers x m).secondNumerator=0->4∣ord x root ->
    0<=ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at h4b ⊢
   exact(u0Q x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
  have hh_pole:(data.pointNumbers x m).secondNumerator=0->ord x root=-1 ->
    -1<=ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at hb ⊢
   exact uAUI x hJnL hPn hQn hcopPQ hRn hJ0 hb
  have hh_4:4∣ord x root -> -1<=ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact(u0Q x hJnL hPn hQn hcopPQ hRn h4b).1
  have hh_mod1:(data.pointNumbers x m).secondNumerator=H->0<ord x root ->
    ord x root % 4=1->0<=ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact uAFq x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have jloc:FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x jet):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact(jetLocal x).1
  have poleJ:0<(data.pointNumbers x m).secondDenominator->0<=ord x jet:=by
   intro hx
   apply(jetLocal x).2
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear*-ht;omega
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have wloc:FifthJet.Trial.uny sel ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact(atW x).1
  have strongPole:sel=.psi->(data.pointNumbers x m).secondNumerator/H=0 ->
    0<(data.pointNumbers x m).secondDenominator->min 0 (ord x root)<=ord x W:=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   intro hsel hz0 hpole
   refine(atW x).2 hsel hz0 ?_
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear*-ht;omega
   rw[ht',mul_zero] at he
   exact hpole.ne' he
  have hnearFull:0<(data.pointNumbers x m).secondNumerator ->
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) ->
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial ->
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν->3<=ord x Rexpr - |ord x root|) /\
     ord x (root+1)=ν /\ FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet) /\
     FifthJet.Trial.uny sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro hGpos hLF hLS
   have hz0:(data.pointNumbers x m).secondDenominator=0:=by
    exact pr.coprime_second.resolve_left hGpos.ne'
   obtain⟨hb0,hνpos,hHν⟩ :=
    uAX3 data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν, ?_, ?_, ?_, ?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have hne:=uAUK x hWn
    nlinarith only[hne,hHpos]
   ·rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<- hord_root x];exact hb0
    exact(u2H x hJnL hPn hQn hcopPQ hRn hb0').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<- hord_root x];exact hb0
    exact(u2H x hJnL hPn hQn hcopPQ hRn hb0').2 (by exact_mod_cast hν4)
   ·rw[rootPlus hr1 x hb0] at jloc wloc
    exact⟨rootPlus hr1 x hb0,jloc,wloc⟩
  have hnear:0<(data.pointNumbers x m).secondNumerator ->
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) ->
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial ->
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν->3<=ord x Rexpr - |ord x root|) /\
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet) /\
     FifthJet.Trial.uny sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro ax bx cx
   obtain⟨w,z,wt,jt,yt,xt,uv,_,rest⟩:=hnearFull ax bx cx
   exact⟨w,z,wt,jt,yt,xt,uv,rest⟩
  have one:=uAjF (D:=D) x
  have one0:0<=uem D x:=by unfold uem;split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  rw[hδ_eq] at one
  rw[hδ_eq,hv_eq] at hs
  have zd:t=.sp->(data.pointNumbers x m).secondDenominator=0 :=
   fun h=>(tnsp h).elim
  constructor
  ·intro sel70 H70 d' valid
   have solo (u:ℤ) (eq:ord x (root+1)=u):
     ubf.Info ubf.solo70 ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      u (ord x V70) (data.pointNumbers x m).secondDenominator:=by
    obtain⟨h1,h2,h3⟩:=(cert70 sel70).2 x
    rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne',<-eq]
    exact ubf.uApW h1 h2 h3
   have basic:ubf.Info ubf.solo70 ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      0 (ord x V70) (data.pointNumbers x m).secondDenominator:=by
    obtain⟨h1,h2,h3⟩:=(cert70 sel70).2 x
    rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
    exact ubf.uApW h1.forget (by intros;omega) (by intros;omega)
   have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
   have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
   obtain⟨hH,h16,_,_⟩:=H_properties j level
   have value:=(moved x m kind atSite pr).uDMO (S:=ord x V70) pr
    one0 one (fun eq=>up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
    hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
    basic hh_pole
    (by
     intro h1 h2 h3
     obtain⟨w,z,wt,jt,yt,xt,uv,eq,_⟩:=hnearFull h1 h2 h3
     exact⟨w,z,wt,jt,yt,xt,uv,solo z eq⟩)
    (by unfold ubf.ubJ;rw[if_neg (by decide)];exact H70) valid
   unfold ubf.Line53.atSite at value
   exact value
  constructor
  ·constructor
   ·constructor
    .constructor
     .intro ks p' d' lev eligible
      have valid:=eligible.2.2.2
      have ne:((ubf.uj5 sel):ubf.Mode53)≠.even:=ubf.uj5.ne sel
      rw[ite_eq_right ne] at valid
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
      have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
      obtain⟨hH,h16,_,_⟩:=H_properties j level
      have value:=(moved x m kind atSite pr).utj (m:=(ubf.uj5 sel)) (S:=ord x W) pr
       one0 one (fun eq=>up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
       hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
       (by rw[ubf.uj5.bare];exact ubf.uj5.read ks wloc.forget strongPole) (fun _=>hh_pole) (fun h=>False.elim (h.elim (ubf.uj5.nf sel) (ubf.uj5.ng sel)))
       (by
        intro h1 h2 h3
        obtain⟨w,z,wt,jt,yt,xt,uv,_,fresh⟩:=hnear h1 h2 h3
        exact⟨w,z,wt,jt,yt,xt,uv,ubf.uj5.read ks fresh strongPole⟩)
       lev valid
      unfold ubf.Line53.atSite at value
      exact value
     .intro ks p' d' c79 lev eligible
      have valid:=eligible.2.2.2.2
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
      have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
      obtain⟨hH,h16,_,_⟩:=H_properties j level
      have value:=(moved x m kind atSite pr).site79 (m:=(ubf.uj5 sel)) (S:=ord x W) pr
       one0 one (fun eq=>up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
       hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
       (by rw[ubf.uj5.bare];exact ubf.uj5.read ks wloc.forget strongPole) (fun _=>hh_pole) (fun h=>False.elim (h.elim (ubf.uj5.nf sel) (ubf.uj5.ng sel)))
       (by
        intro h1 h2 h3
        obtain⟨w,z,wt,jt,yt,xt,uv,_,fresh⟩:=hnear h1 h2 h3
        exact⟨w,z,wt,jt,yt,xt,uv,ubf.uj5.read ks fresh strongPole⟩)
       lev valid
      unfold ubf.Line53.atSite at value
      exact value
    ·intro ks p' d' u73 lev hn73 hp73 hl73 valid
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
     have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
     obtain⟨hH,h16,_,_⟩:=H_properties j level
     have value:=(moved x m kind atSite pr).uA33 (m:=(ubf.uj5 sel)) (S:=ord x W) pr
      one0 one (fun eq=>up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
      hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (by rw[ubf.uj5.bare];exact ubf.uj5.read ks wloc.forget strongPole) (fun _=>hh_pole) (fun h=>False.elim (h.elim (ubf.uj5.nf sel) (ubf.uj5.ng sel)))
      (by
       intro h1 h2 h3
       obtain⟨w,z,wt,jt,yt,xt,uv,_,fresh⟩:=hnear h1 h2 h3
       exact⟨w,z,wt,jt,yt,xt,uv,ubf.uj5.read ks fresh strongPole⟩)
      (by rw[ucj];omega) (by rw[ucj];omega)
      (by rw[ucj];omega) lev valid
     unfold ubf.Line53.atSite at value
     unfold ucl.upo
     rw[hδ_eq,hv_eq]
     exact value
   ·intro ks p' d' lev eligible
    have valid:=eligible.2.2.2
    have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
    have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
    obtain⟨hH,h16,_,_⟩:=H_properties j level
    have value:=(moved x m kind atSite pr).uA30 (m:=(ubf.uj5 sel)) (S:=ord x W) pr
     one0 one (fun eq=>up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
     hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
     (by rw[ubf.uj5.bare];exact ubf.uj5.read ks wloc.forget strongPole) (fun _=>hh_pole) (fun h=>False.elim (h.elim (ubf.uj5.nf sel) (ubf.uj5.ng sel)))
     (by
      intro h1 h2 h3
      obtain⟨w,z,wt,jt,yt,xt,uv,_,fresh⟩:=hnear h1 h2 h3
      exact⟨w,z,wt,jt,yt,xt,uv,ubf.uj5.read ks fresh strongPole⟩)
     lev valid
    unfold ubf.Line53.atSite at value
    exact value
  constructor
  ·intro t' P' Q' qp rg sp vz val plus
   have zv:t'= -512->(data.pointNumbers x m).secondDenominator=0:=by
    intro h
    exact uAEx x B.den (by exact_mod_cast sp h)
   exact(moved x m kind atSite pr).old.uBTt pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (uf0 j J x) t' (uem D x)
    mode (ord x jet) sel (ord x W) P' vz Q' qp val plus (fun eq=>up1 (eq ▸ atSite)) rg one0 one hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
    hh_lo hh_unit hh_4 hh_mod1 hh_pole jloc.forget poleJ wloc.forget strongPole hnear (uhB D cut pole x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 cut pole x atSite pr)
    (data.uAV5 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
  constructor
  ·intro psi t' P' Q' qp rg sp vz val plus
   have zv:t'= -512->(data.pointNumbers x m).secondDenominator=0:=by
    intro h
    exact uAEx x B.den (by exact_mod_cast sp h)
   have blend (ν:ℤ) (wn:FifthJet.Trial.uny sel ((data.pointNumbers x m).secondNumerator/H)
     (ord x root) ν (ord x W)) :
     ubf.uzt a0 ((data.pointNumbers x m).secondNumerator/H)
      (data.pointNumbers x m).secondDenominator (ord x root) ν
      ((14-a0)*ord x W+a0*ord x Wd):=by
    rw[psi] at wn
    refine⟨ord x W,ord x Wd,rfl,wn,strongPole psi,?_,?_,?_⟩
    ·unfold Wd
     split
     ·clear*-W x;omega
     next nz=>exact ugV x Wn nz
    ·intro z
     have dz:rationalDerivative W=0:=by
      by_contra nu
      unfold a0 at z
      rw[if_neg nu] at z
      split at z<;>clear*-z<;>omega
     by_contra no
     exact(uq2 x Wn (by clear*-no;omega)).1 dz
    ·intro nz hj hb
     have dd:rationalDerivative W≠0:=by
      intro eq
      exact nz (by unfold a0;rw[if_pos eq])
     unfold Wd
     rw[if_neg dd]
     rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne'] at hj
     exact seven psi x hj hb dd
   refine(moved x m kind atSite pr).old.uBTr pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (uf0 j J x) t' (uem D x)
    (ord x jet) a0 rate ((14-a0)*ord x W+a0*ord x Wd) P' vz Q' qp val plus (fun eq=>up1 (eq ▸ atSite)) rg one0 one hs zv
    (ucl.uy8 data x m pr) hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
    hh_lo hh_unit hh_4 hh_mod1 hh_pole (blend 0 wloc.forget) ?_ (uhB D cut pole x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 cut pole x atSite pr)
    (data.uAV5 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
   intro a b c
   obtain⟨w,z,wt,jt,yt,xt,uv,_,jj⟩:=hnear a b c
   exact⟨w,z,wt,jt,yt,xt,uv,blend z jj⟩
  intro ks
  refine uBTx pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (uf0 j J x) (uem D x)
   one0 hs hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 ?_ ?_ ?_
  ·rw[ks] at wloc
   exact wloc.1.2
  ·intro eq beq
   have hj:(JL.rootMultiplicity x:ℤ)=1:=by
    rw[hJmult] at eq
    exact mul_left_cancel₀ hHpos.ne' (eq.trans (mul_one H).symm)
   exact FifthJet.Trial.earn60 hJnL henL rn hr1 (at2 ks) hRn x hj (copL x hj) beq
  ·intro a b c
   obtain⟨w,z,wt,jt,yt,xt,uv,_⟩:=hnear a b c
   exact⟨w,z,wt,jt,yt,xt,uv⟩
 have hone_sum:=urE D sites hsub_one
 have hth_sum:=uo9 D cap sites hsub_th
 have hlow_sum:=umP D sites
 have hc_cap:=u09 A B j J e Jn en df gPow dPow sites
 have hR_cap:=uAGf A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
 have hlog_deg:spatialDegree log <=-1:=utG rn hdr
 have hlog_le0:H*spatialDegree log <=-H:=by nlinarith only[hlog_deg,hHpos]
 obtain⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have hsum_R_mul :
   4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites, |ord x root|)) <=
    8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[<- Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hR_cap
 have hdZ:spatialDegree zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have hroot_sum :
   H*spatialDegree root=4*((B.den.natDegree:ℤ)+spatialDegree kV -
    (2*spatialDegree dV+spatialDegree yV)+(spatialDegree gV-spatialDegree rV)):=by
  have hx:∀ x∈sites,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain⟨kind,site⟩:=ujT D cap x
   obtain⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
   exact u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have eq:=Finset.sum_congr (rfl:sites=sites) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,
   ucW root sites hsub_root,ucW zV sites hsub_z,hdZ,
   ucW kV sites hsub_k,ucW dV sites hsub_d,
   ucW gV sites hsub_g,ucW yV sites hsub_y,
   ucW rV sites hsub_r] using eq
 have numL:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective hjK]
  exact_mod_cast dg
 let U:ℤ:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have heq:H*(spatialDegree root-4*((JL.natDegree:ℤ)-(eL.natDegree:ℤ))) =
   8*(B.den.natDegree:ℤ)+2*spatialDegree (udG p q r)-4*U-4*spatialDegree R:=by
  unfold U
  unfold kV dV yV gV rV at hroot_sum
  linarith only[hroot_sum,numL,denL,hdK,hdD,hdR,hdY,hdG]
 rw[heq] at capW0
 rw[mul_assoc] at capW0
 let delta:=8*(B.den.natDegree:ℤ)+2*spatialDegree (udG p q r)-4*U-4*spatialDegree R
 have capW:2*(H*spatialDegree W)<=sel.umu (B.den.natDegree:ℤ) Y41 delta:=by
  refine capW0.trans ?_
  unfold delta
  cases sel<;>simp only[FifthJet.Trial.umu]<;>omega
 have hcDiv:H ∣ ∑ x∈sites,uf0 j J x:=by
  apply Finset.dvd_sum
  intro x _
  exact dvd_mul_right _ _
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps44:=ucG.caps47 A B j J e Jn en gPow dPow num43 sites
 have min43:4*(B.den.natDegree:ℤ)+2*H<=((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast minY43
 obtain⟨mn,dz,dy,dc'⟩:=uAXL A B bn width j J e gPow dPow sites
 have caps:=ucG.usJ A B j J e Jn en gPow dPow num43 sites
 have extraFlat71:=ucG.uASU
   (fun f h y=>ucG.uADG.uATX (algebraMap BF64 _) f h y)
   A B j J e Jn en df gPow dPow num43 sites
 have rec49:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
  exact_mod_cast usT D cut pole sites
 have bsum:(∑x∈sites,(uhB D cut pole x:ℤ))+25*(∑x∈sites,max (2*ord x ds-2) 0)<=
    (ujD D cut pole:ℤ)+(ukG T₀:ℤ):=by
  exact add_le_add rec49 (by rw[Finset.mul_sum];exact uAkK T₀ tn sites)
 let claim65:=fun (ks:sel≠.skip)=>ubf.uAo2 (sp:=ucl.uqW A B) (heavy:=(heavy79 D cut pole T₀:ℤ)) bsum (m:=(ubf.uj5 sel)) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))) (S:=H*spatialDegree W) caps extraFlat71 (by positivity) mn hc_cap hsum_R_mul dz dy dc'
  (dvd_mul_right _ _) hdK hlow_sum rec49 hlog_le0 (by
  have cast:=ubf.uj5.fee (y:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) ks capW
  unfold delta at cast
  push_cast at cast ⊢
  exact cast) (by
   intro level78 mode78 neg78 gap78 lo78 hi78
   have split78:=ucG.cashBand77 A B j J e Jn en gPow dPow num43 sites d78 top78 level78 gap78 lo78 hi78
   exact ubf.debt78 sel H (B.den.natDegree:ℤ) ((alphaY (C A.eta) B.num B.den).natDegree:ℤ) _ d78 (H*spatialDegree W) delta capW0 split78 level78 mode78 neg78) (by
   have cc16:=ucG.umB.uShift16x79 A B j J e Jn en gPow dPow num43 sites d78 (fun k ok=>top64x79 k (.inl ok))
   have cc79:=ucG.umB.uA9U A B j J e Jn en gPow dPow num43 sites d78 top64x79
   exact ubf.reducedCash79 sel H (B.den.natDegree:ℤ) ((alphaY (C A.eta) B.num B.den).natDegree:ℤ) _ d78 (H*spatialDegree W) delta capW0 floor79 cc79 cc16) (by
   intro lp79 mp79 np79
   exact ubf.cash128x79 sel H (B.den.natDegree:ℤ) ((alphaY (C A.eta) B.num B.den).natDegree:ℤ) d78 (H*spatialDegree W) delta capW0 floor79 lp79 mp79 np79) (by
   intro la79 ma79
   exact ubf.cash256x79 sel H (B.den.natDegree:ℤ) ((alphaY (C A.eta) B.num B.den).natDegree:ℤ) d78 (H*spatialDegree W) delta capW0 floor79 ks la79 ma79) (by
   intro lev79 hm79 neg79
   exact ubf.debt462x79 sel H (B.den.natDegree:ℤ) ((alphaY (C A.eta) B.num B.den).natDegree:ℤ) d78 (H*spatialDegree W) delta capW0 floor79 lev79 hm79 neg79) (by
   intro hf
   exact(ubf.uj5.nf sel hf).elim) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).2.1.1.1.1 ks p' d' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW W sites hsub_W,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' c79 lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).2.1.1.1.2 ks p' d' c79 lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW W sites hsub_W,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[heavy79_sum D cut pole T₀ tn sites hsub_one] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' u73 lev hn73 hp73 hl73 valid
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).2.1.1.2 ks p' d' u73 lev hn73 hp73 hl73 valid)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW W sites hsub_W,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum,ucl.uACI A B sites hsub_g] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).2.1.2 ks p' d' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW W sites hsub_W,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total)
 by_cases use76:ubf.AuxNear76 (cut.natDegree:ℤ) (pole.natDegree:ℤ) (ujD D cut pole:ℤ) (T₀.natDegree:ℤ) (spatialDegree R) (B.den.natDegree:ℤ)
   (spatialDegree (udG p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ)
 ·dsimp only
  left;left;right
  unfold U at use76
  push_cast at use76 ⊢
  exact use76
 have paid70 (sel70:sel=.aux) (H70:H=16):u7d (spatialDegree R) (B.den.natDegree:ℤ)
   (spatialDegree (udG p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ):=by
  have fee70:2*(H*spatialDegree V70)<=3*(4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
   have hv:=(cert70 sel70).1
   rw[mul_assoc] at hv
   clear*-hv ye Y41
   unfold Y41 at ye
   omega
  have totalHigh:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 sel70 H70 _ ubf.uDbN)
  simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
   ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
   ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
   ucW log sites hsub_log,ucW V70 sites hsub_V70,ucW dc sites hsub_dc,
   hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
   osum,asum] at totalHigh
  rw[hdG,hdY,hdR,hdD] at totalHigh
  have totalJ:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 sel70 H70 _ ubf.uDbO)
  simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
   ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
   ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
   ucW log sites hsub_log,ucW V70 sites hsub_V70,ucW dc sites hsub_dc,
   hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
   osum,asum] at totalJ
  rw[hdG,hdY,hdR,hdD] at totalJ
  have totalT:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 sel70 H70 _ ubf.uTiny76)
  simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
   ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
   ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
   ucW log sites hsub_log,ucW V70 sites hsub_V70,ucW dc sites hsub_dc,
   hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
   osum,asum] at totalT
  rw[hdG,hdY,hdR,hdD] at totalT
  have auxPair:=ucG.pair76 A B j J e Jn en gPow dPow num43 sites H70
  dsimp only at auxPair
  by_cases sm:((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=12048
  ·have jointCap78:ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites<=6781:=by
    have xy:=caps.direct
    clear*-xy sm auxPair
    omega
   exfalso
   apply use76
   have totalF:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 sel70 H70 _ ubf.uFit76)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW V70 sites hsub_V70,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at totalF
   rw[hdG,hdY,hdR,hdD] at totalF
   have totalN:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 sel70 H70 _ ubf.uBack76)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW V70 sites hsub_V70,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at totalN
   rw[hdG,hdY,hdR,hdD] at totalN
   have totalF80:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 sel70 H70 _ ubf.nearF80)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW V70 sites hsub_V70,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at totalF80
   rw[hdG,hdY,hdR,hdD] at totalF80
   have totalW80:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 sel70 H70 _ ubf.nearW80)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW V70 sites hsub_V70,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at totalW80
   rw[hdG,hdY,hdR,hdD] at totalW80
   exact ubf.nearBill76 (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ)) (δ:=(T₀.natDegree:ℤ))
    (a:=(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)))
    hc_cap hdK hlow_sum (by exact hlog_le0.trans (by rw[H70]))
    fee70 caps.direct (by rw[H70] at min43;exact min43) sm jointCap78 (by clear*-sm auxPair;omega) rec49 totalT totalF totalN totalF80 totalW80
  have band77:let y:ℤ:=(alphaY (C A.eta) B.num B.den).natDegree
              let w:=ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites
              65536<=y\/320*w<=2097152+133*y/\12048<=y/\4096*w<=2097152+2131*y:=by
   have x:(2:ℕ)^j=2^4:=by exact_mod_cast (show ((2^j:ℕ):ℤ)=16 from H70)
   have eq:=Nat.pow_right_injective (by decide:2>(1:ℕ)) x
   rw[eq] at gPow dPow num43
   have sharp:=ucG.uA2fStrict A B J e Jn en gPow dPow num43 sites
   have tail79:=ucG.tail16aux79 A B J e Jn en gPow dPow num43 sites
   clear*-auxPair sm sharp tail79
   dsimp only at sharp tail79 ⊢
   omega
  exact ubf.uDbP (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ)) (δ:=(T₀.natDegree:ℤ))
   (a:=(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)))
   hc_cap hsum_R_mul hdK hlow_sum (by exact hlog_le0.trans (by rw[H70]))
   (by positivity) (by positivity) (by positivity) fee70 caps.direct band77 totalHigh totalJ totalT
 have paid:=ubf.uBU5 t sel H (spatialDegree R) (B.den.natDegree:ℤ)
   (spatialDegree (udG p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ (cut.natDegree:ℤ) (pole.natDegree:ℤ) (ujD D cut pole:ℤ) (by positivity) (by positivity) hdK hc_cap hlog_le0 hsum_R_mul hlow_sum
   capW (fun ks=>by
    have bill:=Finset.sum_le_sum (fun x hx=>(hpoint x hx).2.2.2.2 ks)
    simp only[pay60,Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
     ucW gV sites hsub_g,ucW rV sites hsub_r,ucW kV sites hsub_k,
     ucW dV sites hsub_d,ucW yV sites hsub_y,ucW log sites hsub_log,
     hth_sum] at bill
    rw[hdG,hdY,hdR,hdD] at bill
    unfold U
    have h16:16<=H:=by
     have le:(2:ℕ)^4<=2^j:=Nat.pow_le_pow_right (by decide) level
     unfold H;exact_mod_cast (show 16<=(2:ℕ)^j from le)
    linarith only[bill,hdK,hc_cap,hlow_sum,hlog_le0,hsum_R_mul,h16])
   range min43 caps44 a0 (H*spatialDegree Wd) pair
   (fun psi a t' P' Q' qp ha rg sp vz val plus=>by
    subst a
    have sum43:=Finset.sum_le_sum (fun x hx=>(hpoint x hx).2.2.2.1 psi t' P' Q' qp rg sp vz val plus)
    simp only[ubf.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,<- Finset.mul_sum,
     ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
     ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
     ucW jet sites hsub_jet,ucW log sites hsub_log,ucW W sites hsub_W,
     ucW Wd sites hsub_Wd,ucW dc sites hsub_dc,hdC,ucW dp sites hsub_dp,hdP,hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have hx:H*((14-a0)*spatialDegree W+a0*spatialDegree Wd) =
      (14-a0)*(H*spatialDegree W)+a0*(H*spatialDegree Wd):=by ring
    rw[hx] at sum43
    have rec49:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
     exact_mod_cast usT D cut pole sites
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
   (fun t' P' Q' qp rg sp vz val plus=>by
    have sum43:=Finset.sum_le_sum (fun x hx=>(hpoint x hx).2.2.1 t' P' Q' qp rg sp vz val plus)
    simp only[ubf.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,<- Finset.mul_sum,
     ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
     ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
     ucW jet sites hsub_jet,ucW log sites hsub_log,ucW W sites hsub_W,
     ucW dc sites hsub_dc,hdC,ucW dp sites hsub_dp,hdP,hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
     exact_mod_cast usT D cut pole sites
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
   ((((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)):ℚ) (fun hh ks=>by
    have w:=claim65 ks
    have heq:min H 2048=16:=by omega
    rw[heq] at w
    constructor
    ·intro hsel
     rw[hsel] at w
     have uz8:=paid70 hsel hh
     push_cast at uz8 ⊢
     exact uz8
    ·intro hsel
     rw[hsel] at w
     have uz8:=ubf.uCSL w.plainB.plain (by positivity) (by positivity) (by positivity)
     push_cast at uz8 ⊢
     exact uz8)
 dsimp only
 rcases paid with src|⟨lo,ks⟩
 ·left
  rcases src with easy|⟨hh,psi⟩
  ·left;left;unfold U at easy;push_cast at easy ⊢;exact easy
  right
  have w:=claim65 (by rw[psi];intro h;cases h)
  rw[psi] at w
  have heq:min H 2048=16:=by omega
  rw[heq] at w
  unfold U at w
  push_cast at w ⊢
  exact w
 right
 have levels:=(ubf.uASd j H rfl lo).1
 right
 refine⟨(ubf.uj5 sel),min H 2048,ubf.uj5.ne sel,levels,(fun h=>False.elim (ubf.uj5.nf sel h)),(fun h=>False.elim (ubf.uj5.ng sel h)),?_⟩
 have claim:=claim65 ks
 unfold U at claim
 push_cast at claim ⊢
 exact⟨claim.plainB.plain,fun _=>claim⟩
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.ube
end UnitAlphaWallHeight6436
end ProofsAlphaWallHeight6436
