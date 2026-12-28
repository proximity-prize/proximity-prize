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
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F)
def rowY:List BF64:=[elt 0xffcf359ea65baeb3,elt 0x76c0795493fcf409,elt 0xa40ffd4e06ea1aa1,elt 0x8a99eb0c5e3c1eda,elt 0xef3c7477ff8d5acc,elt 0xf9ac7625f5d22961]
def rowH:List BF64:=[elt 0x267f6aa6ce996f7a,elt 0x6f75f36a7873e231,elt 0x16941a265c10468b,elt 0x6061cb072f7aa142,elt 0x8957049b12f4a7be,elt 0xeaf4a4d5bc58ac8a,elt 0x7f7730a41d864a39,elt 0xe1026c0546bf7e3e,elt 0xfa80863af55b38b0,elt 1]
def rowT:List BF64:=[elt 0xe96c7ceae8d15dc1,elt 0x80a7609bd095b0d0,elt 0x19dcf195134e6966,elt 0xd88409a3b227d5c1,elt 0x65e491b298f1e59a]
def x4m:List BF64:=[elt 0xf1852c9720e8a385,elt 0x2a035f7810c5511b,elt 0x4a873f63810aae22,elt 0x97f7c5aaf122909e]
private theorem a8:ujv=plus rowY (ucw.shift 6 rowH):=by decide +kernel
private theorem a9:ucw.sq ueg=plus (plus rowT (ucw.scale (elt 0x927cc21a760e432c) ueg)) (ucw.shift 6 [elt 0x2cac6141d5191de5]):=by decide +kernel
private theorem ab:rowY=plus (plus (ucw.scale (elt 0x8a4f01d937e5ad23) ueg) (ucw.scale (elt 0xbab012093fc9647d) rowT)) x4m:=by decide +kernel
theorem high67:linear η ujv=linear η rowY+(linear η rowH)^64:=by
 unfold linear
 rw[a8,lplus,lshift]
 rfl
theorem degH67:(linear η rowH).natDegree=512:=
 udv η rowH 9 (by decide) (by decide +kernel)
def unt:Shape (linear η ueg) (linear η rowY) where
 t:=linear η rowT
 z:=linear η x4m
 β:=η (elt 0x927cc21a760e432c)
 γ:=η (elt 0x8a4f01d937e5ad23)
 δ:=η (elt 0xbab012093fc9647d)
 q:=(linear η [elt 0x2cac6141d5191de5])^64
 dl:=udv η ueg 5 (by decide) (by decide +kernel)
 dy:=udv η rowY 5 (by decide) (by decide +kernel)
 dt:=udv η rowT 4 (by decide) (by decide +kernel)
 dz:=udv η x4m 3 (by decide) (by decide +kernel)
 dq:=⟨_,rfl⟩
 qd:=by rw[natDegree_pow];exact Nat.mul_le_mul_left 64 (ujC η _ 0 (by decide))
 low:=by
  unfold linear
  rw[←lsq,a9,lplus,lplus,lscale,lshift]
  rfl
 high:=by
  unfold linear
  conv => lhs;rw[ab,lplus,lplus,lscale,lscale]
  rfl
theorem u0G (xs:List BF64):derivative (linear η xs)=C (η (YKN xs 0)):=by
 cases xs with
 | nil=>simp [linear,ucw.leval,YKN]
 | cons a as=>
  rw[YME,derivative_add,derivative_C_mul,derivative_X,derivative_expand]
  rw[CharP.cast_eq_zero (R:=F[X]) 2];simp [YKN]
theorem u1v:∃ a:F,a≠0/\derivative (linear η ueg)=C a:=
 ⟨_,(map_ne_zero η).mpr (show YKN ueg 0≠0 from by decide +kernel),u0G η _⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
private theorem uATS {d f g t h l y:F[X]} (s:Shape l y)
 (dh:h.natDegree=512) (lo:246<=t.natDegree) (hi:t.natDegree<=269)
 (dd:d.natDegree<=6) (df:f.natDegree<=6) (dg:g.natDegree<=6)
 (low:h=d*t^2+f*t+g) (high:t=y+(d^64*l^2+f^64*l+g^64)):
 d.natDegree=0/\f.natDegree<=4/\t.natDegree=256:=by
 let w:=d^64*l^2+f^64*l+g^64
 obtain ⟨hw,_,fw,_,_⟩:=u5Y s d f g
 have dw:w.natDegree=t.natDegree:=by
  have wy:w=t-y:=by unfold w;rw[high];ring
  apply le_antisymm
  ·rw[wy];exact (natDegree_sub_le _ _).trans (max_le le_rfl (s.dy.trans_le (by omega)))
  have m:t.natDegree<=max y.natDegree w.natDegree:=by
   rw[high];apply natDegree_add_le
  rw[s.dy] at m;omega
 have hr:=hw.rest
 change w.natDegree%64=0\/w.natDegree%64=16\/w.natDegree%64=32 at hr
 change 64*f.natDegree<=w.natDegree at fw
 have dt:t.natDegree=256:=by omega
 have tn:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 refine ⟨?_,by omega,dt⟩
 by_cases z:d=0
 ·simp[z]
 have big:=natDegree_mul z (pow_ne_zero 2 tn)
 rw[natDegree_pow] at big
 have small:(f*t).natDegree<=f.natDegree+t.natDegree:=natDegree_mul_le
 rw[low,add_assoc,natDegree_add_eq_left_of_natDegree_lt] at dh
 ·omega
 apply lt_of_le_of_lt (natDegree_add_le _ _);omega
private theorem aj {d f g t h l y:F[X]} (dt:t.natDegree=256)
 (dh:(derivative h).natDegree=0) (dy:(derivative y).natDegree=0)
 (dn:derivative l≠0) (dl:(derivative l).natDegree=0)
 (dd:d.natDegree=0) (df:f.natDegree<=4) (dg:g.natDegree<=6)
 (low:h=d*t^2+f*t+g) (high:t=y+(d^64*l^2+f^64*l+g^64)):
 f.natDegree=0:=by
 have ds (x:F[X]):derivative (x^2)=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative x) x,CharTwo.add_self_eq_zero]
 have am:derivative d=0:=by
  obtain ⟨r,hr⟩:=natDegree_eq_zero.mp dd
  rw[←hr,derivative_C]
 have d1:derivative h=derivative f*t+f*derivative t+derivative g:=by
  rw[low]
  simp only[map_add,derivative_mul,ds,am,zero_mul,mul_zero,zero_add,add_zero]
 have d2:derivative t=derivative y+f^64*derivative l:=by
  conv => lhs;rw[high]
  simp only[map_add,derivative_mul,ds,u0E,zero_mul,mul_zero,zero_add,add_zero]
 by_contra nz
 have fn:f≠0:=by intro z;apply nz;rw[z,natDegree_zero]
 have td:(derivative t).natDegree=64*f.natDegree:=by
  have mul:=(natDegree_mul (pow_ne_zero 64 fn) dn)
  rw[natDegree_pow] at mul
  rw[d2,natDegree_add_eq_right_of_natDegree_lt (by omega),mul,dl,add_zero]
 have tn:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have nf:derivative t≠0:=by intro z;rw[z,natDegree_zero] at td;omega
 have md:=natDegree_mul fn nf
 have gd:=natDegree_derivative_le g
 have sz:(f*derivative t+derivative g).natDegree=(f*derivative t).natDegree:=
   natDegree_add_eq_left_of_natDegree_lt (by omega)
 rw[d1,add_assoc] at dh
 by_cases z:derivative f=0
 ·rw[z,zero_mul,zero_add] at dh;omega
 have vd:=natDegree_mul z tn
 have fd:=natDegree_derivative_le f
 rw[dom67 (p:=derivative f*t) (q:=f*derivative t+derivative g) (by omega)] at dh
 omega
theorem x4q (η:BF64 →+* F) {d f g t:F[X]} (lo:246<=t.natDegree) (hi:t.natDegree<=269)
 (dd:d.natDegree<=6) (df:f.natDegree<=6) (dg:g.natDegree<=6)
 (low:linear η rowH=d*t^2+f*t+g)
 (high:t=linear η rowY+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64)):
 d.natDegree=0/\f.natDegree=0:=by
 obtain ⟨dz,df',dt⟩:=uATS (unt η) (degH67 η) lo hi dd df dg low high
 obtain ⟨r,nr,dr⟩:=u1v η
 exact ⟨dz,aj dt (by rw[u0G,natDegree_C]) (by rw[u0G,natDegree_C])
  (by rw[dr];exact C_ne_zero.mpr nr) (by rw[dr,natDegree_C]) dz df' dg low high⟩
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
theorem k_u (a b:F[X]):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6
private theorem ai {d f g t h y l:F[X]}
 (low:h=d*t^2+f*t+g) (high:t=y+(d^64*l^2+f^64*l+g^64)):
 y+h^64=t+f^64*(l+t^64)+d^64*(l+t^64)^2:=by
 rw[low,k_u,k_u,mul_pow,mul_pow,CharTwo.add_sq]
 linear_combination (norm:=(ring_nf;try simp [CharTwo.two_eq_zero])) -high
private theorem ak (η:BF64 →+* F):
 linear η YKR=linear η ueg+(linear η ujv)^64:=by
 have j:YKR=plus ueg (ucw.shift 6 ujv):=by decide +kernel
 unfold linear;rw[j,lplus,lshift];rfl
theorem x4r (η:BF64 →+* F) {d f g t:F[X]} (lo:246<=t.natDegree) (hi:t.natDegree<=269)
 (dd:d.natDegree<=6) (df:f.natDegree<=6) (dg:g.natDegree<=6)
 (low:linear η rowH=d*t^2+f*t+g)
 (high:t=linear η rowY+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64)):False:=by
 obtain ⟨d0,f0⟩:=x4q η lo hi dd df dg low high
 obtain ⟨u,ue⟩:=natDegree_eq_zero.mp d0
 obtain ⟨v,ve⟩:=natDegree_eq_zero.mp f0
 let l:=linear η ueg
 let U:=l+t^64
 apply KcB η U ((v^64)^64) ((u^64)^64)
 ·rw[ak,high67,ai low high,←ue,←ve]
  change l+(t+(C v)^64*U+(C u)^64*U^2)^64=_
  rw[k_u,k_u,mul_pow,mul_pow,map_pow,map_pow,map_pow,map_pow]
  change _=l+t^64+_+_
  ring
 apply lt_of_le_of_lt (natDegree_add_le _ _)
 have dl:l.natDegree=32:=(unt η).dl
 rw[natDegree_pow,dl];omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
private theorem al [IsAlgClosed F] {e c M:F[X]}
 (mn:M≠0) (cn:c≠0) (en:e≠0) (de:e.natDegree<=21)
 (eq:c^64=e*M) (cap:∀x:F,M.rootMultiplicity x<=2):
 c.natDegree=0/\e.natDegree=0:=by
 have cz:c.natDegree=0:=by
  by_contra nz
  have nd:c.degree≠0:=by intro d;apply nz;rw[natDegree,d];rfl
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_root c nd
  have dv:(Polynomial.X-C x)^64∣e*M:=eq ▸ pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hx) 64
  have m:=(le_rootMultiplicity_iff (mul_ne_zero en mn)).mpr dv
  rw[rootMultiplicity_mul (mul_ne_zero en mn)] at m
  have h:=cap x
  have t:e.rootMultiplicity x<=e.natDegree:=by
   classical
   rw[←count_roots]
   exact (Multiset.count_le_card _ _).trans (card_roots' _)
  omega
 have h:=congrArg natDegree eq
 rw[natDegree_pow,natDegree_mul en mn,cz] at h
 exact ⟨cz,by omega⟩
private theorem a7 {c:F[X]} (cn:c≠0) (cz:c.natDegree=0) (u:F[X]):
 ∃v:F[X],u=c*v/\u.natDegree=v.natDegree:=by
 obtain ⟨x,hx⟩:=natDegree_eq_zero.mp cz
 have nx:x≠0:=by intro z;apply cn;rw[←hx,z,map_zero]
 exact ⟨C x⁻¹*u,by rw[←hx,←mul_assoc,←map_mul,mul_inv_cancel₀ nx,map_one,one_mul],
  (natDegree_C_mul (inv_ne_zero nx)).symm⟩
theorem k_v [IsAlgClosed F] (η:BF64 →+* F) {c d f g p e M:F[X]}
 (mn:M≠0) (cn:c≠0) (en:e≠0) (de:e.natDegree<=21)
 (hp:246<=p.natDegree) (dp:p.natDegree<=269)
 (dd:d.natDegree<=6) (df:f.natDegree<=6) (dg:g.natDegree<=6)
 (eq:c^64=e*M) (cap:∀x:F,M.rootMultiplicity x<=2)
 (low:c*e^2*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*c^64=e*(linear η rowY*c^64+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64))):False:=by
 obtain ⟨cz,ez⟩:=al mn cn en de eq cap
 obtain ⟨t,tp,td⟩:=a7 en ez p
 obtain ⟨D,du,Dd⟩:=a7 cn cz d
 obtain ⟨B,bu,Bd⟩:=a7 cn cz f
 obtain ⟨G,gu,Gd⟩:=a7 cn cz g
 apply x4r (d:=D) (f:=B) (g:=G) (t:=t) η (by omega) (by omega)
    (by omega) (by omega) (by omega)
 ·apply mul_left_cancel₀ (mul_ne_zero cn (pow_ne_zero 2 en))
  rw[du,bu,gu,tp] at low
  rw[←CharTwo.neg_eq (D*t^2+B*t+G)]
  linear_combination low
 apply mul_left_cancel₀ (mul_ne_zero en (pow_ne_zero 64 cn))
 rw[du,bu,gu,tp,mul_pow,mul_pow,mul_pow] at high
 linear_combination high
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitUnit67
