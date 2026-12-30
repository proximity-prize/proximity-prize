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
variable {F:Type} [Field F] [CharP F 2] (η:BF64→+*F)
def A5z:List BF64:=[HE 18433010755362860723,HE 8556972696170984457,HE 11821946058436123297,HE 9987272087023918810,HE 17238781532404800204,HE 17990884516848347489]
def BHh:List BF64:=[HE 2774053160146792314,HE 8031593149098091057,HE 1626954117443241611,HE 6945055332103790914,HE 9896383770254419902,HE 16930338137087454346,HE 9184863446473525817,HE 16213640378404798014,HE 18050574894283569328,HE 1]
def CaB:List BF64:=[HE 16819956056692186561,HE 9270484580301123792,HE 1863629968400869734,HE 15601605607791515073,HE 7342153488776947098]
def Dgg:List BF64:=[HE 17403365362646950789,HE 3027368343805186331,HE 5370330777261878818,HE 10950438356955336862]
private theorem CHJ:ujv=plus A5z (ucw.shift 6 BHh):=by decide+kernel
private theorem Imw:ucw.sq ueg=plus (plus CaB (ucw.scale (HE 10555525045555184428) ueg)) (ucw.shift 6 [HE 3219054769039023589]):=by decide+kernel
private theorem Imx:A5z=plus (plus (ucw.scale (HE 9966186532851526947) ueg) (ucw.scale (HE 13452271917889840253) CaB)) Dgg:=by decide+kernel
theorem Da6:linear η ujv=linear η A5z+(linear η BHh)^64:=by
 unfold linear
 rw[CHJ,Agc,BXK]
 rfl
theorem EHr:(linear η BHh).natDegree=512:=
 udv η BHh 9 (by decide) (by decide+kernel)
def unt:Shape (linear η ueg) (linear η A5z) where
 t:=linear η CaB
 z:=linear η Dgg
 β:=η (HE 10555525045555184428)
 γ:=η (HE 9966186532851526947)
 δ:=η (HE 13452271917889840253)
 q:=(linear η [HE 3219054769039023589])^64
 dl:=udv η ueg 5 (by decide) (by decide+kernel)
 dy:=udv η A5z 5 (by decide) (by decide+kernel)
 dt:=udv η CaB 4 (by decide) (by decide+kernel)
 dz:=udv η Dgg 3 (by decide) (by decide+kernel)
 dq:=⟨_,rfl⟩
 qd:=by rw[natDegree_pow];exact Nat.mul_le_mul_left 64 (ujC η _ 0 (by decide))
 low:=by
  unfold linear
  rw[<-lsq,Imw,Agc,Agc,A4J,BXK]
  rfl
 high:=by
  unfold linear
  conv=>lhs;rw[Imx,Agc,Agc,A4J,A4J]
  rfl
theorem u0G (xs:List BF64):derivative (linear η xs)=C (η (pI xs 0)):=by
 cases xs with
 | nil=>simp [linear,ucw.leval,pI]
 | cons a as=>
  rw[F9O,derivative_add,derivative_C_mul,derivative_X,derivative_expand]
  rw[CharP.cast_eq_zero (R:=F[X]) 2];simp [pI]
theorem u1v:∃ a:F,a≠0/\ derivative (linear η ueg)=C a:=
 ⟨_,(map_ne_zero η).mpr (show pI ueg 0≠0 from by decide+kernel),u0G η _⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
private theorem HCp {d f g t h l y:F[X]} (s:Shape l y)
 (dh:h.natDegree=512) (lo:246<=t.natDegree) (hi:t.natDegree<=269)
 (dd:d.natDegree<=6) (df:f.natDegree<=6) (dg:g.natDegree<=6)
 (low:h=d*t^2+f*t+g) (high:t=y+(d^64*l^2+f^64*l+g^64)):
 d.natDegree=0/\ f.natDegree<=4/\ t.natDegree=256:=by
 let w:=d^64*l^2+f^64*l+g^64
 obtain ⟨hw,_,fw,_,_⟩:=u5Y s d f g
 have dw:w.natDegree=t.natDegree:=by
  have wy:w=t-y:=by unfold w;rw[high];ring
  apply le_antisymm
  .rw[wy];exact (natDegree_sub_le _ _).trans (max_le le_rfl (s.dy.trans_le (by omega)))
  have m:t.natDegree<=max y.natDegree w.natDegree:=by
   rw[high];apply natDegree_add_le
  rw[s.dy] at m;omega
 have hr:=hw.ADd
 change w.natDegree%64=0 \/w.natDegree%64=16 \/w.natDegree%64=32 at hr
 change 64*f.natDegree<=w.natDegree at fw
 have dt:t.natDegree=256:=by omega
 have tn:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 refine ⟨?_,by omega,dt⟩
 by_cases z:d=0
 .simp[z]
 have Qm:=natDegree_mul z (pow_ne_zero 2 tn)
 rw[natDegree_pow] at Qm
 have small:(f*t).natDegree<=f.natDegree+t.natDegree:=natDegree_mul_le
 rw[low,add_assoc,natDegree_add_eq_left_of_natDegree_lt] at dh
 .omega
 apply lt_of_le_of_lt (natDegree_add_le _ _);omega
private theorem K3 {d f g t h l y:F[X]} (dt:t.natDegree=256)
 (dh:(derivative h).natDegree=0) (dy:(derivative y).natDegree=0)
 (dn:derivative l≠0) (dl:(derivative l).natDegree=0)
 (dd:d.natDegree=0) (df:f.natDegree<=4) (dg:g.natDegree<=6)
 (low:h=d*t^2+f*t+g) (high:t=y+(d^64*l^2+f^64*l+g^64)):
 f.natDegree=0:=by
 have ds (x:F[X]):derivative (x^2)=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative x) x,CharTwo.add_self_eq_zero]
 have dd0:derivative d=0:=by
  obtain ⟨r,hr⟩:=natDegree_eq_zero.mp dd
  rw[<-hr,derivative_C]
 have d1:derivative h=derivative f*t+f*derivative t+derivative g:=by
  rw[low]
  simp only[map_add,derivative_mul,ds,dd0,zero_mul,mul_zero,zero_add,add_zero]
 have d2:derivative t=derivative y+f^64*derivative l:=by
  conv=>lhs;rw[high]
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
 .rw[z,zero_mul,zero_add] at dh;omega
 have vd:=natDegree_mul z tn
 have fd:=natDegree_derivative_le f
 rw[CXH (p:=derivative f*t) (q:=f*derivative t+derivative g) (by omega)] at dh
 omega
theorem O4o (η:BF64→+*F) {d f g t:F[X]} (lo:246<=t.natDegree) (hi:t.natDegree<=269)
 (dd:d.natDegree<=6) (df:f.natDegree<=6) (dg:g.natDegree<=6)
 (low:linear η BHh=d*t^2+f*t+g)
 (high:t=linear η A5z+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64)):
 d.natDegree=0/\ f.natDegree=0:=by
 obtain ⟨dz,df',dt⟩:=HCp (unt η) (EHr η) lo hi dd df dg low high
 obtain ⟨r,nr,dr⟩:=u1v η
 exact ⟨dz,K3 dt (by rw[u0G,natDegree_C]) (by rw[u0G,natDegree_C])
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
theorem Er7 (a b:F[X]):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6
private theorem Il7 {d f g t h y l:F[X]}
 (low:h=d*t^2+f*t+g) (high:t=y+(d^64*l^2+f^64*l+g^64)):
 y+h^64=t+f^64*(l+t^64)+d^64*(l+t^64)^2:=by
 rw[low,Er7,Er7,mul_pow,mul_pow,CharTwo.add_sq]
 linear_combination (norm:=(ring_nf;try simp [CharTwo.two_eq_zero])) -high
private theorem HCe (η:BF64→+*F):
 linear η Ai1=linear η ueg+(linear η ujv)^64:=by
 have j:Ai1=plus ueg (ucw.shift 6 ujv):=by decide+kernel
 unfold linear;rw[j,Agc,BXK];rfl
theorem Rp5 (η:BF64→+*F) {d f g t:F[X]} (lo:246<=t.natDegree) (hi:t.natDegree<=269)
 (dd:d.natDegree<=6) (df:f.natDegree<=6) (dg:g.natDegree<=6)
 (low:linear η BHh=d*t^2+f*t+g)
 (high:t=linear η A5z+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64)):False:=by
 obtain ⟨d0,f0⟩:=O4o η lo hi dd df dg low high
 obtain ⟨u,ue⟩:=natDegree_eq_zero.mp d0
 obtain ⟨v,ve⟩:=natDegree_eq_zero.mp f0
 let l:=linear η ueg
 let U:=l+t^64
 apply Mrf η U ((v^64)^64) ((u^64)^64)
 .rw[HCe,Da6,Il7 low high,<-ue,<-ve]
  change l+(t+(C v)^64*U+(C u)^64*U^2)^64=_
  rw[Er7,Er7,mul_pow,mul_pow,map_pow,map_pow,map_pow,map_pow]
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
private theorem K2 [IsAlgClosed F] {e c M:F[X]}
 (mn:M≠0) (cn:c≠0) (en:e≠0) (de:e.natDegree<=21)
 (eq:c^64=e*M) (Kw:∀x:F,M.rootMultiplicity x<=2):
 c.natDegree=0/\ e.natDegree=0:=by
 have cz:c.natDegree=0:=by
  by_contra nz
  have nd:c.degree≠0:=by intro d;apply nz;rw[natDegree,d];rfl
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_root c nd
  have dv:(Polynomial.X-C x)^64∣e*M:=eq ▸ pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hx) 64
  have m:=(le_rootMultiplicity_iff (mul_ne_zero en mn)).mpr dv
  rw[rootMultiplicity_mul (mul_ne_zero en mn)] at m
  have h:=Kw x
  have t:e.rootMultiplicity x<=e.natDegree:=by
   classical
   rw[<-count_roots]
   exact (Multiset.count_le_card _ _).trans (card_roots' _)
  omega
 have h:=congrArg natDegree eq
 rw[natDegree_pow,natDegree_mul en mn,cz] at h
 exact ⟨cz,by omega⟩
private theorem EaZ {c:F[X]} (cn:c≠0) (cz:c.natDegree=0) (u:F[X]):
 ∃v:F[X],u=c*v/\ u.natDegree=v.natDegree:=by
 obtain ⟨x,hx⟩:=natDegree_eq_zero.mp cz
 have nx:x≠0:=by intro z;apply cn;rw[<-hx,z,map_zero]
 exact ⟨C x⁻¹*u,by rw[<-hx,<-mul_assoc,<-map_mul,mul_inv_cancel₀ nx,map_one,one_mul],
    (natDegree_C_mul (inv_ne_zero nx)).symm⟩
theorem O5p [IsAlgClosed F] (η:BF64→+*F) {c d f g p e M:F[X]}
 (mn:M≠0) (cn:c≠0) (en:e≠0) (de:e.natDegree<=21)
 (hp:246<=p.natDegree) (dp:p.natDegree<=269)
 (dd:d.natDegree<=6) (df:f.natDegree<=6) (dg:g.natDegree<=6)
 (eq:c^64=e*M) (Kw:∀x:F,M.rootMultiplicity x<=2)
 (low:c*e^2*linear η BHh+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*c^64=e*(linear η A5z*c^64+(d^64*(linear η ueg)^2+f^64*linear η ueg+g^64))):False:=by
 obtain ⟨cz,ez⟩:=K2 mn cn en de eq Kw
 obtain ⟨t,tp,td⟩:=EaZ en ez p
 obtain ⟨D,du,Dd⟩:=EaZ cn cz d
 obtain ⟨B,bu,Bd⟩:=EaZ cn cz f
 obtain ⟨G,gu,Gd⟩:=EaZ cn cz g
 apply Rp5 (d:=D) (f:=B) (g:=G) (t:=t) η (by omega) (by omega)
    (by omega) (by omega) (by omega)
 .apply mul_left_cancel₀ (mul_ne_zero cn (pow_ne_zero 2 en))
  rw[du,bu,gu,tp] at low
  rw[<-CharTwo.neg_eq (D*t^2+B*t+G)]
  linear_combination low
 apply mul_left_cancel₀ (mul_ne_zero en (pow_ne_zero 64 cn))
 rw[du,bu,gu,tp,mul_pow,mul_pow,mul_pow] at high
 linear_combination high
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitUnit67
