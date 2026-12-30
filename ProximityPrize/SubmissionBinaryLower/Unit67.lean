import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.NoSmall67
set_option Elab.async false
set_option linter.all false
section UnitThin67
section EarlierProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open ucw Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)
def rowY:List BF64:=[elt 0xffcf359ea65baeb3,elt 0x76c0795493fcf409,elt 0xa40ffd4e06ea1aa1,elt 0x8a99eb0c5e3c1eda,elt 0xef3c7477ff8d5acc,elt 0xf9ac7625f5d22961]
def rowH:List BF64:=[elt 0x267f6aa6ce996f7a,elt 0x6f75f36a7873e231,elt 0x16941a265c10468b,elt 0x6061cb072f7aa142,elt 0x8957049b12f4a7be,elt 0xeaf4a4d5bc58ac8a,elt 0x7f7730a41d864a39,elt 0xe1026c0546bf7e3e,elt 0xfa80863af55b38b0,elt 1]
def rowT:List BF64:=[elt 0xe96c7ceae8d15dc1,elt 0x80a7609bd095b0d0,elt 0x19dcf195134e6966,elt 0xd88409a3b227d5c1,elt 0x65e491b298f1e59a]
def rowZ:List BF64:=[elt 0xf1852c9720e8a385,elt 0x2a035f7810c5511b,elt 0x4a873f63810aae22,elt 0x97f7c5aaf122909e]
private lemma splitH:ujv=plus rowY (ucw.shift 6 rowH):=by decide +kernel
private lemma splitL:ucw.sq ueg=plus (plus rowT (ucw.scale (elt 0x927cc21a760e432c) ueg)) (ucw.shift 6 [elt 0x2cac6141d5191de5]):=by decide +kernel
private lemma splitY:rowY=plus (plus (ucw.scale (elt 0x8a4f01d937e5ad23) ueg) (ucw.scale (elt 0xbab012093fc9647d) rowT)) rowZ:=by decide +kernel
lemma high67:linear η ujv=linear η rowY+(linear η rowH)^64:=by
 unfold linear;rw[splitH,lplus,lshift]
 rfl
lemma degH67:(linear η rowH).natDegree=512:=
 udv η rowH 9 (by decide) (by decide +kernel)
def unt:Shape (linear η ueg) (linear η rowY) where
 t:=linear η rowT
 z:=linear η rowZ
 β:=η (elt 0x927cc21a760e432c)
 γ:=η (elt 0x8a4f01d937e5ad23)
 δ:=η (elt 0xbab012093fc9647d)
 q:=(linear η [elt 0x2cac6141d5191de5])^64
 dl:=udv η ueg 5 (by decide) (by decide +kernel)
 dy:=udv η rowY 5 (by decide) (by decide +kernel)
 dt:=udv η rowT 4 (by decide) (by decide +kernel)
 dz:=udv η rowZ 3 (by decide) (by decide +kernel)
 dq:=⟨_,rfl⟩
 qd:=by rw[natDegree_pow];exact Nat.mul_le_mul_left 64 (ujC η _ 0 (by decide))
 low:=by
  unfold linear;rw[<-lsq,splitL,lplus,lplus,lscale,lshift]
  rfl
 high:=by
  unfold linear
  conv=>lhs;rw[splitY,lplus,lplus,lscale,lscale]
  rfl
lemma u0G (xs:List BF64):derivative (linear η xs)=C (η (atIndex xs 0)):=by
 cases xs with
 | nil=>simp [linear,ucw.leval,atIndex]
 | cons a as=>
  rw[uAA7,derivative_add,derivative_C_mul,derivative_X,derivative_expand];rw[CharP.cast_eq_zero (R:=F[X]) 2];simp [atIndex]
lemma u1v:∃ a:F,a≠0 /\ derivative (linear η ueg)=C a:=
 ⟨_,(map_ne_zero η).mpr (show atIndex ueg 0≠0 from by decide +kernel),u0G η _⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
private lemma uATS {d f g t h l y:F[X]}(s:Shape l y)(c:h.natDegree=512)(v:246<=t.natDegree)(r:t.natDegree<=269)(n:d.natDegree<=6)(o:f.natDegree<=6)(p:g.natDegree<=6)(b:h=d*t^2+f*t+g)(a:t=y+(d^64*l^2+f^64*l+g^64)):
 d.natDegree=0 /\ f.natDegree<=4 /\ t.natDegree=256:=by
 let w:=d^64*l^2+f^64*l+g^64;obtain ⟨hw,_,fw,_,_⟩:=u5Y s d f g
 have q:w.natDegree=t.natDegree:=by
  have j:w=t-y:=by unfold w;rw[a];ring
  apply le_antisymm
  .rw[j];exact (natDegree_sub_le _ _).trans (max_le le_rfl (s.dy.trans_le (by omega)))
  have m:t.natDegree<=max y.natDegree w.natDegree:=by
   rw[a];apply natDegree_add_le
  rw[s.dy] at m;omega
 have e:=hw.rest;change w.natDegree%64=0 \/ w.natDegree%64=16 \/ w.natDegree%64=32 at e;change 64*f.natDegree<=w.natDegree at fw;have dt:t.natDegree=256:=by omega
 have i:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 refine ⟨?_,by omega,dt⟩
 by_cases z:d=0
 .simp[z]
 have big:=natDegree_mul z (pow_ne_zero 2 i);rw[natDegree_pow] at big;have k:(f*t).natDegree<=f.natDegree+t.natDegree:=natDegree_mul_le;rw[b,add_assoc,natDegree_add_eq_left_of_natDegree_lt] at c
 .omega
 apply lt_of_le_of_lt (natDegree_add_le _ _);omega
private lemma uDKY {d f g t h l y:F[X]}(dt:t.natDegree=256)(a:(derivative h).natDegree=0)(dy:(derivative y).natDegree=0)(o:derivative l≠0)(n:(derivative l).natDegree=0)(m:d.natDegree=0)(df:f.natDegree<=4)(dg:g.natDegree<=6)(i:h=d*t^2+f*t+g)(c:t=y+(d^64*l^2+f^64*l+g^64)):
 f.natDegree=0:=by
 have ds (x:F[X]):derivative (x^2)=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative x) x,CharTwo.add_self_eq_zero]
 have e:derivative d=0:=by
  obtain ⟨r,hr⟩:=natDegree_eq_zero.mp m;rw[<-hr,derivative_C]
 have j:derivative h=derivative f*t+f*derivative t+derivative g:=by
  rw[i];simp only[map_add,derivative_mul,ds,e,zero_mul,mul_zero,zero_add,add_zero]
 have k:derivative t=derivative y+f^64*derivative l:=by
  conv=>lhs;rw[c]
  simp only[map_add,derivative_mul,ds,u0E,zero_mul,mul_zero,zero_add,add_zero]
 by_contra nz
 have b:f≠0:=by intro z;apply nz;rw[z,natDegree_zero]
 have v:(derivative t).natDegree=64*f.natDegree:=by
  have mul:=(natDegree_mul (pow_ne_zero 64 b) o);rw[natDegree_pow] at mul;rw[k,natDegree_add_eq_right_of_natDegree_lt (by omega),mul,n,add_zero]
 have w:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have s:derivative t≠0:=by intro z;rw[z,natDegree_zero] at v;omega
 have md:=natDegree_mul b s;have gd:=natDegree_derivative_le g
 have sz:(f*derivative t+derivative g).natDegree=(f*derivative t).natDegree:=
   natDegree_add_eq_left_of_natDegree_lt (by omega)
 rw[j,add_assoc] at a
 by_cases z:derivative f=0
 .rw[z,zero_mul,zero_add] at a;omega
 have vd:=natDegree_mul z w;have fd:=natDegree_derivative_le f;rw[dom67 (p:=derivative f*t) (q:=f*derivative t+derivative g) (by omega)] at a
 omega
lemma thin67 (η:BF64 →+* F) {d f g t:F[X]}(j:246<=t.natDegree)(i:t.natDegree<=269)(e:d.natDegree<=6)(h:f.natDegree<=6)(c:g.natDegree<=6)(b:linear η rowH=d*t^2+f*t+g)(a:t=linear η rowY+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64)):
 d.natDegree=0 /\ f.natDegree=0:=by
 obtain ⟨dz,df',dt⟩:=uATS (unt η) (degH67 η) j i e h c b a;obtain ⟨r,nr,dr⟩:=u1v η
 exact ⟨dz,uDKY dt (by rw[u0G,natDegree_C]) (by rw[u0G,natDegree_C])
    (by rw[dr];exact C_ne_zero.mpr nr) (by rw[dr,natDegree_C]) dz df' c b a⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitThin67
section UnitUnit67
section EarlierProof
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
lemma plus64 (a b:F[X]):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6
private lemma join67 {d f g t h y l:F[X]}(b:h=d*t^2+f*t+g)(a:t=y+(d^64*l^2+f^64*l+g^64)):
 y+h^64=t+f^64*(l+t^64)+d^64*(l+t^64)^2:=by
 rw[b,plus64,plus64,mul_pow,mul_pow,CharTwo.add_sq];linear_combination (norm:=(ring_nf;try simp [CharTwo.two_eq_zero])) -a
private lemma uAPg (η:BF64 →+* F):
 linear η row21=linear η ueg+(linear η ujv)^64:=by
 have j:row21=plus ueg (ucw.shift 6 ujv):=by decide +kernel
 unfold linear;rw[j,lplus,lshift];rfl
lemma uBgn (η:BF64 →+* F) {d f g t:F[X]}(j:246<=t.natDegree)(i:t.natDegree<=269)(c:d.natDegree<=6)(e:f.natDegree<=6)(h:g.natDegree<=6)(b:linear η rowH=d*t^2+f*t+g)(a:t=linear η rowY+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64)):False:=by
 obtain ⟨d0,f0⟩:=thin67 η j i c e h b a;obtain ⟨u,ue⟩:=natDegree_eq_zero.mp d0;obtain ⟨v,ve⟩:=natDegree_eq_zero.mp f0;let l:=linear η ueg;let U:=l+t^64;apply uA91 η U ((v^64)^64) ((u^64)^64)
 .rw[uAPg,high67,join67 b a,<-ue,<-ve]
  change l+(t+(C v)^64*U+(C u)^64*U^2)^64=_;rw[plus64,plus64,mul_pow,mul_pow,map_pow,map_pow,map_pow,map_pow];change _=l+t^64+_+_;ring
 apply lt_of_le_of_lt (natDegree_add_le _ _);have dl:l.natDegree=32:=(unt η).dl;rw[natDegree_pow,dl];omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
private lemma uBhE [IsAlgClosed F] {e c M:F[X]}(b:M≠0)(k:c≠0)(a:e≠0)(l:e.natDegree<=21)(g:c^64=e*M)(cap:∀x:F,M.rootMultiplicity x<=2):
 c.natDegree=0 /\ e.natDegree=0:=by
 have f:c.natDegree=0:=by
  by_contra nz
  have j:c.degree≠0:=by intro d;apply nz;rw[natDegree,d];rfl
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_root c j;have i:(Polynomial.X-C x)^64∣e*M:=g ▸ pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hx) 64;have m:=(le_rootMultiplicity_iff (mul_ne_zero a b)).mpr i;rw[rootMultiplicity_mul (mul_ne_zero a b)] at m;have h:=cap x
  have t:e.rootMultiplicity x<=e.natDegree:=by
   classical
   rw[<-count_roots];exact (Multiset.count_le_card _ _).trans (card_roots' _)
  omega
 have h:=congrArg natDegree g;rw[natDegree_pow,natDegree_mul a b,f] at h;exact ⟨f,by omega⟩
private lemma quo67 {c:F[X]}(b:c≠0)(d:c.natDegree=0)(u:F[X]):
 ∃v:F[X],u=c*v /\ u.natDegree=v.natDegree:=by
 obtain ⟨x,hx⟩:=natDegree_eq_zero.mp d;have a:x≠0:=by intro z;apply b;rw[<-hx,z,map_zero]
 exact ⟨C x⁻¹*u,by rw[<-hx,<-mul_assoc,<-map_mul,mul_inv_cancel₀ a,map_one,one_mul],
    (natDegree_C_mul (inv_ne_zero a)).symm⟩
lemma unit67 [IsAlgClosed F](η:BF64 →+* F) {c d f g p e M:F[X]}(l:M≠0)(a:c≠0)(b:e≠0)(j:e.natDegree<=21)(r:246<=p.natDegree)(q:p.natDegree<=269)(m:d.natDegree<=6)(n:f.natDegree<=6)(o:g.natDegree<=6)(k:c^64=e*M)(cap:∀x:F,M.rootMultiplicity x<=2)(i:c*e^2*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)(h:p*c^64=e*(linear η rowY*c^64+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64))):False:=by
 obtain ⟨cz,ez⟩:=uBhE l a b j k cap;obtain ⟨t,tp,td⟩:=quo67 b ez p;obtain ⟨D,du,Dd⟩:=quo67 a cz d;obtain ⟨B,bu,Bd⟩:=quo67 a cz f;obtain ⟨G,gu,Gd⟩:=quo67 a cz g
 apply uBgn (d:=D) (f:=B) (g:=G) (t:=t) η (by omega) (by omega)
    (by omega) (by omega) (by omega)
 .apply mul_left_cancel₀ (mul_ne_zero a (pow_ne_zero 2 b))
  rw[du,bu,gu,tp] at i;rw[<-CharTwo.neg_eq (D*t^2+B*t+G)];linear_combination i
 apply mul_left_cancel₀ (mul_ne_zero b (pow_ne_zero 64 a));rw[du,bu,gu,tp,mul_pow,mul_pow,mul_pow] at h;linear_combination h
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitUnit67
