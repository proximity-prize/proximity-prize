import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.NoSmall67
set_option Elab.async false
set_option linter.all false
section UnitThin67
section EarlierProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Fq Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)
def akR:List BF64:=[iU 18433010755362860723,iU 8556972696170984457,iU 11821946058436123297,iU 9987272087023918810,iU 17238781532404800204,iU 17990884516848347489]
def aph:List BF64:=[iU 2774053160146792314,iU 8031593149098091057,iU 1626954117443241611,iU 6945055332103790914,iU 9896383770254419902,iU 16930338137087454346,iU 9184863446473525817,iU 16213640378404798014,iU 18050574894283569328,iU 1]
def aWo:List BF64:=[iU 16819956056692186561,iU 9270484580301123792,iU 1863629968400869734,iU 15601605607791515073,iU 7342153488776947098]
def brc:List BF64:=[iU 17403365362646950789,iU 3027368343805186331,iU 5370330777261878818,iU 10950438356955336862]
private lemma aNv:ujv=plus akR (Fq.shift 6 aph):=by decide+kernel
private lemma eC9:Fq.sq ueg=plus (plus aWo (Fq.scale (iU 10555525045555184428) ueg)) (Fq.shift 6 [iU 3219054769039023589]):=by decide+kernel
private lemma eDa:akR=plus (plus (Fq.scale (iU 9966186532851526947) ueg) (Fq.scale (iU 13452271917889840253) aWo)) brc:=by decide+kernel
lemma bdT:linear η ujv=linear η akR+(linear η aph)^64:=by
 unfold linear
 rw[aNv,afO,avk]
 rfl
lemma bHJ:(linear η aph).natDegree=512:=
 Kt η aph 9 (by decide) (by decide+kernel)
def unt:Shape (linear η ueg) (linear η akR) where
 t:=linear η aWo
 z:=linear η brc
 β:=η (iU 10555525045555184428)
 γ:=η (iU 9966186532851526947)
 δ:=η (iU 13452271917889840253)
 q:=(linear η [iU 3219054769039023589])^64
 dl:=Kt η ueg 5 (by decide) (by decide+kernel)
 dy:=Kt η akR 5 (by decide) (by decide+kernel)
 dt:=Kt η aWo 4 (by decide) (by decide+kernel)
 dz:=Kt η brc 3 (by decide) (by decide+kernel)
 dq:=⟨_,rfl⟩
 qd:=by rw[natDegree_pow];exact Nat.mul_le_mul_left 64 (ujC η _ 0 (by decide))
 low:=by
  unfold linear
  rw[<-lsq,eC9,afO,afO,amJ,avk]
  rfl
 high:=by
  unfold linear
  conv=>lhs;rw[eDa,afO,afO,amJ,amJ]
  rfl
lemma u0G(xs:List BF64):derivative (linear η xs)=C (η (Gg xs 0)):=by
 cases xs with
 | nil=>simp[linear,Fq.leval,Gg]
 | cons a as=>
  rw[cK8,derivative_add,derivative_C_mul,derivative_X,derivative_expand]
  rw[CharP.cast_eq_zero (R:=F[X]) 2];simp[Gg]
lemma u1v:∃ a:F,a≠0/\derivative (linear η ueg)=C a:=
 ⟨_,(map_ne_zero η).mpr (show Gg ueg 0≠0 from by decide+kernel),u0G η _⟩
end
end ProximityPrize.SubmissionBinaryLower.DE.A67
end EarlierProof
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
private lemma drT{d f g t h l y:F[X]}(s:Shape l y)
 (k:h.natDegree=512)(x:246<=t.natDegree)(v:t.natDegree<=269)
 (q:d.natDegree<=6)(r:f.natDegree<=6)(dg:g.natDegree<=6)
 (c:h=d*t^2+f*t+g)(a:t=y+(d^64*l^2+f^64*l+g^64)):
 d.natDegree=0/\f.natDegree<=4/\t.natDegree=256:=by
 let w:=d^64*l^2+f^64*l+g^64
 obtain⟨hw,_,fw,_,_⟩:=u5Y s d f g
 have u:w.natDegree=t.natDegree:=by
  have p:w=t-y:=by unfold w;rw[a];ring
  apply le_antisymm
  ·rw[p];exact(natDegree_sub_le _ _).trans (max_le le_rfl (s.dy.trans_le (by omega)))
  have m:t.natDegree<=max y.natDegree w.natDegree:=by
   rw[a];apply natDegree_add_le
  rw[s.dy] at m;omega
 have n:=hw.Tj
 change w.natDegree%64=0\/w.natDegree%64=16\/w.natDegree%64=32 at n
 change 64*f.natDegree<=w.natDegree at fw
 have j:t.natDegree=256:=by omega
 have o:t≠0:=by intro z;rw[z,natDegree_zero] at j;omega
 refine⟨?_,by omega,j⟩
 by_cases z:d=0
 ·simp[z]
 have b:=natDegree_mul z (pow_ne_zero 2 o)
 rw[natDegree_pow] at b
 have e:(f*t).natDegree<=f.natDegree+t.natDegree:=natDegree_mul_le
 rw[c,add_assoc,natDegree_add_eq_left_of_natDegree_lt] at k
 ·omega
 apply lt_of_le_of_lt (natDegree_add_le _ _);omega
private lemma ml9{d f g t h l y:F[X]}(dt:t.natDegree=256)
 (e:(derivative h).natDegree=0)(dy:(derivative y).natDegree=0)
 (v:derivative l≠0)(u:(derivative l).natDegree=0)
 (s:d.natDegree=0)(D:f.natDegree<=4)(dg:g.natDegree<=6)
 (j:h=d*t^2+f*t+g)(a:t=y+(d^64*l^2+f^64*l+g^64)):
 f.natDegree=0:=by
 have k (x:F[X]):derivative (x^2)=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative x) x,CharTwo.add_self_eq_zero]
 have c:derivative d=0:=by
  obtain⟨r,hr⟩:=natDegree_eq_zero.mp s
  rw[<-hr,derivative_C]
 have n:derivative h=derivative f*t+f*derivative t+derivative g:=by
  rw[j]
  simp only[map_add,derivative_mul,k,c,zero_mul,mul_zero,zero_add,add_zero]
 have o:derivative t=derivative y+f^64*derivative l:=by
  conv=>lhs;rw[a]
  simp only[map_add,derivative_mul,k,u0E,zero_mul,mul_zero,zero_add,add_zero]
 by_contra A
 have m:f≠0:=by intro z;apply A;rw[z,natDegree_zero]
 have B:(derivative t).natDegree=64*f.natDegree:=by
  have b:=(natDegree_mul (pow_ne_zero 64 m) v)
  rw[natDegree_pow] at b
  rw[o,natDegree_add_eq_right_of_natDegree_lt (by omega),b,u,add_zero]
 have C:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have w:derivative t≠0:=by intro z;rw[z,natDegree_zero] at B;omega
 have H:=natDegree_mul m w
 have G:=natDegree_derivative_le g
 have I:(f*derivative t+derivative g).natDegree=(f*derivative t).natDegree:=
   natDegree_add_eq_left_of_natDegree_lt (by omega)
 rw[n,add_assoc] at e
 by_cases z:derivative f=0
 ·rw[z,zero_mul,zero_add] at e;omega
 have J:=natDegree_mul z C
 have E:=natDegree_derivative_le f
 rw[aJ9 (p:=derivative f*t) (q:=f*derivative t+derivative g) (by omega)] at e
 omega
lemma jc2(η:BF64 →+* F){d f g t:F[X]}(j:246<=t.natDegree)(h:t.natDegree<=269)
 (c:d.natDegree<=6)(e:f.natDegree<=6)(dg:g.natDegree<=6)
 (b:linear η aph=d*t^2+f*t+g)
 (a:t=linear η akR+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64)):
 d.natDegree=0/\f.natDegree=0:=by
 obtain⟨dz,df',dt⟩:=drT (unt η) (bHJ η) j h c e dg b a
 obtain⟨r,nr,dr⟩:=u1v η
 exact⟨dz,ml9 dt (by rw[u0G,natDegree_C]) (by rw[u0G,natDegree_C])
    (by rw[dr];exact C_ne_zero.mpr nr) (by rw[dr,natDegree_C]) dz df' dg b a⟩
end
end ProximityPrize.SubmissionBinaryLower.DE.A67
end UnitThin67
section UnitUnit67
section EarlierProof
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
lemma b2l(a b:F[X]):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6
private lemma eB6{d f g t h y l:F[X]}
 (b:h=d*t^2+f*t+g)(a:t=y+(d^64*l^2+f^64*l+g^64)):
 y+h^64=t+f^64*(l+t^64)+d^64*(l+t^64)^2:=by
 rw[b,b2l,b2l,mul_pow,mul_pow,CharTwo.add_sq]
 linear_combination (norm:=(ring_nf;try simp[CharTwo.two_eq_zero])) -a
private lemma drw(η:BF64 →+* F):
 linear η aou=linear η ueg+(linear η ujv)^64:=by
 have j:aou=plus ueg (Fq.shift 6 ujv):=by decide+kernel
 unfold linear;rw[j,afO,avk];rfl
lemma lrf(η:BF64 →+* F){d f g t:F[X]}(j:246<=t.natDegree)(h:t.natDegree<=269)
 (c:d.natDegree<=6)(e:f.natDegree<=6)(dg:g.natDegree<=6)
 (b:linear η aph=d*t^2+f*t+g)
 (a:t=linear η akR+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64)):False:=by
 obtain⟨d0,f0⟩:=jc2 η j h c e dg b a
 obtain⟨u,ue⟩:=natDegree_eq_zero.mp d0
 obtain⟨v,ve⟩:=natDegree_eq_zero.mp f0
 let l:=linear η ueg
 let U:=l+t^64
 apply hBo η U ((v^64)^64) ((u^64)^64)
 ·rw[drw,bdT,eB6 b a,<-ue,<-ve]
  change l+(t+(C v)^64*U+(C u)^64*U^2)^64=_
  rw[b2l,b2l,mul_pow,mul_pow,map_pow,map_pow,map_pow,map_pow]
  change _=l+t^64+_+_
  ring
 apply lt_of_le_of_lt (natDegree_add_le _ _)
 have dl:l.natDegree=32:=(unt η).dl
 rw[natDegree_pow,dl];omega
end
end ProximityPrize.SubmissionBinaryLower.DE.A67
end EarlierProof
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
private lemma lrC[IsAlgClosed F]{e c M:F[X]}
 (b:M≠0)(n:c≠0)(a:e≠0)(o:e.natDegree<=21)
 (g:c^64=e*M)(cap:∀x:F,M.rootMultiplicity x<=2):
 c.natDegree=0/\e.natDegree=0:=by
 have f:c.natDegree=0:=by
  by_contra l
  have k:c.degree≠0:=by intro d;apply l;rw[natDegree,d];rfl
  obtain⟨x,hx⟩:=IsAlgClosed.exists_root c k
  have j:(Polynomial.X-C x)^64∣e*M:=g ▸ pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hx) 64
  have m:=(le_rootMultiplicity_iff (mul_ne_zero a b)).mpr j
  rw[rootMultiplicity_mul (mul_ne_zero a b)] at m
  have h:=cap x
  have t:e.rootMultiplicity x<=e.natDegree:=by
   classical
   rw[<-count_roots]
   exact(Multiset.count_le_card _ _).trans (card_roots' _)
  omega
 have h:=congrArg natDegree g
 rw[natDegree_pow,natDegree_mul a b,f] at h
 exact⟨f,by omega⟩
private lemma bSx{c:F[X]}(b:c≠0)(d:c.natDegree=0)(u:F[X]):
 ∃v:F[X],u=c*v/\u.natDegree=v.natDegree:=by
 obtain⟨x,hx⟩:=natDegree_eq_zero.mp d
 have a:x≠0:=by intro z;apply b;rw[<-hx,z,map_zero]
 exact⟨C x⁻¹*u,by rw[<-hx,<-mul_assoc,<-map_mul,mul_inv_cancel₀ a,map_one,one_mul],
    (natDegree_C_mul (inv_ne_zero a)).symm⟩
lemma jd9[IsAlgClosed F](η:BF64 →+* F){c d f g p e M:F[X]}
 (m:M≠0)(b:c≠0)(j:e≠0)(k:e.natDegree<=21)
 (r:246<=p.natDegree)(q:p.natDegree<=269)
 (n:d.natDegree<=6)(o:f.natDegree<=6)(dg:g.natDegree<=6)
 (l:c^64=e*M)(cap:∀x:F,M.rootMultiplicity x<=2)
 (h:c*e^2*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (a:p*c^64=e*(linear η akR*c^64+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64))):False:=by
 obtain⟨cz,ez⟩:=lrC m b j k l cap
 obtain⟨t,tp,td⟩:=bSx j ez p
 obtain⟨D,du,Dd⟩:=bSx b cz d
 obtain⟨B,bu,Bd⟩:=bSx b cz f
 obtain⟨G,gu,Gd⟩:=bSx b cz g
 apply lrf (d:=D) (f:=B) (g:=G) (t:=t) η (by omega) (by omega)
    (by omega) (by omega) (by omega)
 ·apply mul_left_cancel₀ (mul_ne_zero b (pow_ne_zero 2 j))
  rw[du,bu,gu,tp] at h
  rw[<-CharTwo.neg_eq (D*t^2+B*t+G)]
  linear_combination h
 apply mul_left_cancel₀ (mul_ne_zero j (pow_ne_zero 64 b))
 rw[du,bu,gu,tp,mul_pow,mul_pow,mul_pow] at a
 linear_combination a
