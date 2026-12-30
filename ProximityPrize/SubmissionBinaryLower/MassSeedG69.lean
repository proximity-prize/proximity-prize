import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
import ProximityPrize.SubmissionBinaryLower.QuarticRange68
import ProximityPrize.SubmissionBinaryLower.JointMain67
import ProximityPrize.SubmissionBinaryLower.CubicLayer67
import ProximityPrize.SubmissionBinaryLower.JointSixteen65
import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option Elab.async false
set_option linter.all false
section _Merged_JointInject67
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucw
private def uAja:List BF64:=[elt 0x8e987a0d3c4aa087,elt 0xaf7d848924655358,elt 0x4df345bcd459dc11,elt 0x393cddb239b3343b,elt 0x3eccaf5d29796257,elt 0xcc39f7dd62b4c883,elt 0xa2bc1b00c8156114,elt 0xf4ab3c47ecb6809d,elt 0x7e2030111e843ae2,elt 0xc08c5d6fe93ce314,elt 0xaef4b15d445e6377,elt 0x81bdb287cd5bb6d3]
private lemma uBaC:combine 4 (elt 0xac146d65da91909b) (elt 1) high7 low7=uAja ++ List.replicate 1 0:=by decide +kernel
private def uAjb:List BF64:=[elt 0x7f49899b1eccbca9,elt 0xc27e3cb2ec79ee22,elt 0xf91b0f5039901981,elt 0x5a23537ab8aa7779,elt 0x2b6b41df9d602f2e,elt 0xf3c386f6e81f18ac,elt 0xf407fe8f15e1991,elt 0x5f2382f862898a6f,elt 0x9756747645c13ab9,elt 0x9f5df6ae30c05bd6,elt 0x9639f2faf666c007]
private lemma uBaD:combine 3 (elt 0x5fdc687806160cd8) (elt 0x81bdb287cd5bb6d3) uAja low7=uAjb ++ List.replicate 1 0:=by decide +kernel
private def uAjg:List BF64:=[elt 0x5e0622dd803b0d7a,elt 0x896c19b4f9f997bb,elt 0x6196fa4a3ba33c32,elt 0xc14fcf10d51f2d73,elt 0x358795e88d1b1c8,elt 0x14d6e0946f03737e,elt 0xc9ed71f65d5a2285,elt 0xd6f1fb9c0c15f304,elt 0xe8fda99b7f772ca5,elt 0x95578b948e013135]
private lemma uBaN:combine 2 (elt 0xe9ddf0e6b026155b) (elt 0x9639f2faf666c007) uAjb low7=uAjg ++ List.replicate 1 0:=by decide +kernel
private def uAjh:List BF64:=[elt 0xd55205a8e65272b0,elt 0x819182e72063bbfd,elt 0x6cda4f690a6df423,elt 0x95740c7affd055a7,elt 0xac538f7d122b12dc,elt 0x5adf5bdbe2dcce4c,elt 0xe171a67903cf0445,elt 0xc90b2601b9347c86,elt 0xdd6945e1568b7690]
private lemma uBaO:combine 1 (elt 0x59bb4300a09c0d78) (elt 0x95578b948e013135) uAjg low7=uAjh ++ List.replicate 1 0:=by decide +kernel
private def uAG4:List BF64:=[elt 0xe9786d413095856e,elt 0x11845912dd926005,elt 0x3ba0f34cf564c253,elt 0x8633c89fb2b3a414,elt 0xd8344d68b86e2cf5,elt 0x6ea40517f5f8eb16,elt 0x9d089049a233c3d9,elt 0x70111c0d81c7127f]
private lemma uBaP:combine 0 (elt 0xe50fb9e2a4a1585f) (elt 0xdd6945e1568b7690) uAjh low7=uAG4 ++ List.replicate 1 0:=by decide +kernel
private def uAji:List BF64:=[elt 0x7326507b451fef67,elt 0x96524b53b35dbe50,elt 0x76288c99e130cd71,elt 0x8d45c82bcabed4fa,elt 0x9bd3af2b9e0b3d6,elt 0x113924ad31610a79,elt 0x2d6e3a1932dfeb34,elt 0x5540560ab102f1af]
private lemma uBaQ:combine 1 (elt 0x87014b0e1d741225) (elt 0xe50fb9e2a4a1585f) low7 uAG4=uAji ++ List.replicate 1 0:=by decide +kernel
private def uAG5:List BF64:=[elt 0xc49acd0c290d1726,elt 0x70aebdabd7d4e279,elt 0x23706301dd047840,elt 0xd77c73d07cd3f412,elt 0xd0f74859be9e13c6,elt 0x531effa87a96e121,elt 0xaa0a0a7c695bd77d]
private lemma uBaR:combine 0 (elt 0x70111c0d81c7127f) (elt 0x5540560ab102f1af) uAji uAG4=uAG5 ++ List.replicate 1 0:=by decide +kernel
private def uAjj:List BF64:=[elt 0xae0b587e438a14bb,elt 0xb08940ad83847caf,elt 0x50aedcf85334b523,elt 0x8d45885b791dd91,elt 0xcec0f278bb4e1c5,elt 0xa342732746137845,elt 0xa840eeb13e54c533]
private lemma uBaS:combine 1 (elt 0xbeed17e957b8d57b) (elt 0x70111c0d81c7127f) uAG4 uAG5=uAjj ++ List.replicate 1 0:=by decide +kernel
private def uAG6:List BF64:=[elt 0x481d40e16b2e6c9d,elt 0x2deed4e5ac450f69,elt 0x9abc6c2548d550a5,elt 0x5483bb20929bf25,elt 0xc9cb53ad0e9fab3e,elt 0xa493a9d493cc3f4e]
private lemma uBaT:combine 0 (elt 0xaa0a0a7c695bd77d) (elt 0xa840eeb13e54c533) uAjj uAG5=uAG6 ++ List.replicate 1 0:=by decide +kernel
private def uAjk:List BF64:=[elt 0x1f7a295e3f964151,elt 0x814f7b383e28311b,elt 0xbdfb7436b8a61c4e,elt 0x653edfb6a82b91b9,elt 0x608cc1762d1853ed,elt 0x99d1d974cfef7ced]
private lemma uBaU:combine 1 (elt 0xecb38b21af897abe) (elt 0xaa0a0a7c695bd77d) uAG5 uAG6=uAjk ++ List.replicate 1 0:=by decide +kernel
private def uAG1:List BF64:=[elt 0xa3d09e91dd856432,elt 0x121f25a27438394e,elt 0x4326813155ff8479,elt 0x4f9ea26d3fa1b409,elt 0xc75d519a13d26612]
private lemma uBaE:combine 0 (elt 0xa493a9d493cc3f4e) (elt 0x99d1d974cfef7ced) uAjk uAG6=uAG1 ++ List.replicate 1 0:=by decide +kernel
private def uAjc:List BF64:=[elt 0xf857c8c74fa894cd,elt 0x9cafbd5fc3d8dee6,elt 0xf9d7f582aa905fba,elt 0xb5a1f4ba9bb27b63,elt 0x4b270c2cdd53e755]
private lemma uBaF:combine 1 (elt 0x70c3fd6ebf09dce9) (elt 0xa493a9d493cc3f4e) uAG6 uAG1=uAjc ++ List.replicate 1 0:=by decide +kernel
private def uAG2:List BF64:=[elt 0xe3f7b1c56e0d65e4,elt 0xf824987266604871,elt 0x7ae261ae447db40,elt 0x84e3ba444ad614e1]
private lemma uBaG:combine 0 (elt 0xc75d519a13d26612) (elt 0x4b270c2cdd53e755) uAjc uAG1=uAG2 ++ List.replicate 1 0:=by decide +kernel
private def uAjd:List BF64:=[elt 0x9d2b529cdf713d47,elt 0xebef2e263d690836,elt 0x6ba9b5f04de4b439,elt 0xd4cab4459c5913d1]
private lemma uBaH:combine 1 (elt 0xd1f34d65b0bde5eb) (elt 0xc75d519a13d26612) uAG1 uAG2=uAjd ++ List.replicate 1 0:=by decide +kernel
private def uAG3:List BF64:=[elt 0x27823d1bca925af3,elt 0x8612938d2af7a19b,elt 0x45e6cdec931440b3]
private lemma uBaI:combine 0 (elt 0x84e3ba444ad614e1) (elt 0xd4cab4459c5913d1) uAjd uAG2=uAG3 ++ List.replicate 1 0:=by decide +kernel
private def uAje:List BF64:=[elt 0xeea0d19a5b5010d9,elt 0x47369e1b9457b244,elt 0x34829d9a3cb0bee3]
private lemma uBaJ:combine 1 (elt 0xf0a91ccb676c5e6e) (elt 0x84e3ba444ad614e1) uAG2 uAG3=uAje ++ List.replicate 1 0:=by decide +kernel
private def uAV4:List BF64:=[elt 0xca31423785c4704c,elt 0xf8fc2faf7a963b01]
private lemma uBaK:combine 0 (elt 0x45e6cdec931440b3) (elt 0x34829d9a3cb0bee3) uAje uAG3=uAV4 ++ List.replicate 1 0:=by decide +kernel
private def uAjf:List BF64:=[elt 0xea0dfca43c0f13e6,elt 0x869e19d7f6604e8e]
private lemma uBaL:combine 1 (elt 0x148341646e44ab47) (elt 0x45e6cdec931440b3) uAG3 uAV4=uAjf ++ List.replicate 1 0:=by decide +kernel
private def uBAt:List BF64:=[elt 0xc374004e848d2006]
private lemma uBaM:combine 0 (elt 0xf8fc2faf7a963b01) (elt 0x869e19d7f6604e8e) uAjf uAV4=uBAt ++ List.replicate 1 0:=by decide +kernel
lemma uCOU {E:Type*} [Field E] [CharP E 2](ι:BF64 →+* E)(x:E)(a:leval ι low7 x=0)(v:leval ι high7 x=0):x=0:=by
 have n:=lcombine ι 4 1 (elt 0xac146d65da91909b) (elt 1) uAja uBaC v a;have o:=lcombine ι 3 1 (elt 0x5fdc687806160cd8) (elt 0x81bdb287cd5bb6d3) uAjb uBaD n a;have p:=lcombine ι 2 1 (elt 0xe9ddf0e6b026155b) (elt 0x9639f2faf666c007) uAjg uBaN o a;have q:=lcombine ι 1 1 (elt 0x59bb4300a09c0d78) (elt 0x95578b948e013135) uAjh uBaO p a;have e:=lcombine ι 0 1 (elt 0xe50fb9e2a4a1585f) (elt 0xdd6945e1568b7690) uAG4 uBaP q a;have r:=lcombine ι 1 1 (elt 0x87014b0e1d741225) (elt 0xe50fb9e2a4a1585f) uAji uBaQ a e;have f:=lcombine ι 0 1 (elt 0x70111c0d81c7127f) (elt 0x5540560ab102f1af) uAG5 uBaR r e;have s:=lcombine ι 1 1 (elt 0xbeed17e957b8d57b) (elt 0x70111c0d81c7127f) uAjj uBaS e f;have g:=lcombine ι 0 1 (elt 0xaa0a0a7c695bd77d) (elt 0xa840eeb13e54c533) uAG6 uBaT s f;have t:=lcombine ι 1 1 (elt 0xecb38b21af897abe) (elt 0xaa0a0a7c695bd77d) uAjk uBaU f g;have b:=lcombine ι 0 1 (elt 0xa493a9d493cc3f4e) (elt 0x99d1d974cfef7ced) uAG1 uBaE t g;have j:=lcombine ι 1 1 (elt 0x70c3fd6ebf09dce9) (elt 0xa493a9d493cc3f4e) uAjc uBaF g b;have c:=lcombine ι 0 1 (elt 0xc75d519a13d26612) (elt 0x4b270c2cdd53e755) uAG2 uBaG j b;have k:=lcombine ι 1 1 (elt 0xd1f34d65b0bde5eb) (elt 0xc75d519a13d26612) uAjd uBaH b c;have d:=lcombine ι 0 1 (elt 0x84e3ba444ad614e1) (elt 0xd4cab4459c5913d1) uAG3 uBaI k c;have l:=lcombine ι 1 1 (elt 0xf0a91ccb676c5e6e) (elt 0x84e3ba444ad614e1) uAje uBaJ c d;have h:=lcombine ι 0 1 (elt 0x45e6cdec931440b3) (elt 0x34829d9a3cb0bee3) uAV4 uBaK l d;have m:=lcombine ι 1 1 (elt 0x148341646e44ab47) (elt 0x45e6cdec931440b3) uAjf uBaL d h;have i:=lcombine ι 0 1 (elt 0xf8fc2faf7a963b01) (elt 0x869e19d7f6604e8e) uBAt uBaM m h;have w:ι (elt 0xc374004e848d2006)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 0xc374004e848d2006)*x+0=0 at i;exact (mul_eq_zero.mp (by simpa using i:ι (elt 0xc374004e848d2006)*x=0)).resolve_left w
end ProximityPrize.SubmissionBinaryLower.ucw
end _Merged_JointInject67
section UnitMidRange68
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
lemma Frame.uDQF {S:Source BinaryIRSProfile.Field} {h l p:Polynomial BinaryIRSProfile.Field}(f:Frame S 256 8192 h l p)(b:h.natDegree=8192)(c:S.U.Separable)(i:2304<S.U.natDegree)(g:S.U.natDegree<=2560):
 ∃ B:ℕ,Witness S B/\256*B<=8832+129*S.U.natDegree:=by
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top;have d:S.U.natDegree=2432\/S.U.natDegree=2560:=by omega
 have a:max S.e.natDegree p.natDegree<=10:=by omega
 let M:=(8262+3*S.U.natDegree)/7
 have u0:=f.u0e b 10 70 3 7 M a (by omega) (by omega) (by decide) (by decide)
    (by unfold M;omega) (by decide)
 let B:=(8382+134*S.U.natDegree)/256
 have u1:=f.ujm c b u0 10 190 134 256 B a
    (by unfold M;omega) (by unfold B;omega) (by decide) (by decide)
    (by unfold B;omega) (by decide)
 let T:=(8832+129*S.U.natDegree)/256
 have u2:=f.ujm c b u1 10 640 129 256 T a
    (by unfold B;omega) (by unfold T;omega) (by decide) (by decide)
    (by unfold T;omega) (by decide)
 exact ⟨T,u2,by unfold T;omega⟩
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial ucw R67 ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def sixth (a b c d g h i x z:F[X]):F[X]:=
 a*x^6+b*x^5*z+c*x^4*z^2+d*x^3*z^3+g*x^2*z^4+h*x*z^5+i*z^6
variable {l y:F[X]}(s:Basis l y) [PerfectRing F 2]
lemma fourthOne {a:F[X]}(b:Flat a):Small s (a*l^4):=by
 simpa only [fourth,mul_one,zero_mul,add_zero] using
   fourthSmall s b flatClosed.zero flatClosed.zero flatClosed.zero flatClosed.zero
lemma sixthLayer {a b c d g h i:F[X]}(f:Flat a)(j:Flat b)(k:Flat c)(m:Flat d)(n:Flat g)(o:Flat h)(t:Flat i):
 L3 s (sixth a b c d g h i l 1):=by
 have e:=fourthOne s f;have h3:=close3 s
 have r:L3 s (a*l^6):=by
  have p:=h3.add (h3.add (thirdU s e) (h3.scale (thirdL s e) s.a))
   (h3.sc (small3 s e) (show Flat (s.q^128) from ⟨s.q,rfl⟩))
  convert p using 1
  linear_combination a*l^4*s.low
 have u:L3 s (b*l^5):=by
  convert thirdL s (fourthOne s j) using 1
  ring
 convert h3.add (h3.add r u) (small3 s (fourthSmall s k m n o t)) using 1
 unfold fourth sixth;ring
variable (r:Tail s)
lemma lastV {n:F[X]}(d:L3 s n):L4 r (n*s.v):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=d;have h2:=close2 s;have h3:=close3 s;have h4:=close4 s r;have c:L2 s b:=hb;rw[add_mul,mul_assoc,<-_root_.sq,r.mid,mul_add,mul_add,mul_left_comm b (C r.a),mul_left_comm b (C r.b)]
 exact h4.add (h3.lift (h2.times ha s.v) r.w)
  (h4.add (h4.add (h3.times (h2.lift c s.v) r.w)
   (h3.lift (h3.scale (secondU s c) r.a) r.w))
   (h3.lift (h3.scale (h2.times c s.v) r.b) r.w))
lemma lastL {n:F[X]}(c:L3 s n):L4 r (n*l):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=c;rw[add_mul,mul_right_comm b s.v l];exact (close4 s r).add ((close3 s).lift (secondL s ha) r.w) (lastV s r (secondL s hb))
lemma lastU {n:F[X]}(c:L3 s n):L4 r (n*s.u):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=c;rw[add_mul,mul_right_comm b s.v s.u];exact (close4 s r).add ((close3 s).lift (secondU s ha) r.w) (lastV s r (secondU s hb))
lemma uDLO {n u:F[X]}(a:L3 s n)(f:L3 s u):
 ∃b:F[X],L4 r b /\ y*n+u=r.t*n+b:=by
 have h3:=close3 s;have h4:=close4 s r
 refine ⟨_,h4.add (h4.add (h4.add (h4.add
  (h4.scale (lastL s r a) s.d)
  (h4.scale (lastU s r a) s.e))
  (h4.scale (lastV s r a) s.g))
  (h4.scale (h3.times a r.w) r.c))
  (h3.lift f r.w),?_⟩
 linear_combination n*s.top+n*r.top
include r in
lemma jump6 {n u p e:F[X]}(f:L3 s n)(k:L3 s u)(g:n≠0)(d:e≠0)(a:p*n=e*(y*n+u)):
 ∃i:ℕ,p.natDegree=e.natDegree+4*i /\ 0 < i:=by
 obtain ⟨b,hb,ee⟩:=uDLO s r f k;have o:r.t≠0:=by intro z;have:=r.dt;rw[z,natDegree_zero] at this;omega
 have dt:(r.t*n).natDegree=4+n.natDegree:=by rw[natDegree_mul o g,r.dt]
 have q:16∣n.natDegree:=uAXO s f;have db:8∣b.natDegree:=uBN4 s r hb;have l:(r.t*n).natDegree≠b.natDegree:=by omega
 have j:4∣(r.t*n+b).natDegree /\ 4+n.natDegree<=(r.t*n+b).natDegree:=by
  rcases lt_or_gt_of_ne l with lt|gt
  .rw[natDegree_add_eq_right_of_natDegree_lt lt];omega
  rw[natDegree_add_eq_left_of_natDegree_lt gt];omega
 have c:r.t*n+b≠0:=by intro z;rw[z,natDegree_zero] at j;omega
 rw[ee] at a;have m:p≠0:=left_ne_zero_of_mul (a.symm ▸ mul_ne_zero d c);have h:=congrArg Polynomial.natDegree a;rw[natDegree_mul m g,natDegree_mul d c] at h;exact ⟨(p.natDegree-e.natDegree)/4,by omega,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 16500000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
private lemma single {x y a r:F[X]}(b:IsCoprime y x)(dy:1600<y.natDegree)(c:a.natDegree<=1600)(k:ℕ)(e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(b.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans c)
 have d:y≠0:=by intro q;rw[q,natDegree_zero] at dy;lia
 rw[z,zero_mul,zero_add] at e;exact ⟨z,(mul_eq_zero.mp e).resolve_right d⟩
private lemma separate {n m l k j i h g f d c b a x y:F[X]}(e:IsCoprime y x)(dy:1600<y.natDegree)(q:n.natDegree<=1600)(s:m.natDegree<=1600)(t:l.natDegree<=1600)(v:k.natDegree<=1600)(w:j.natDegree<=1600)(aa:i.natDegree<=1600)(ab:h.natDegree<=1600)(ac:g.natDegree<=1600)(ad:f.natDegree<=1600)(ae:d.natDegree<=1600)(o:c.natDegree<=1600)(p:b.natDegree<=1600)(af:a.natDegree<=1600)(eq:n*x^12+m*x^11*y+l*x^10*y^2+k*x^9*y^3+j*x^8*y^4+i*x^7*y^5+h*x^6*y^6+g*x^5*y^7+f*x^4*y^8+d*x^3*y^9+c*x^2*y^10+b*x*y^11+a*y^12=0):
 n=0/\m=0/\l=0/\k=0/\j=0/\i=0/\h=0/\g=0/\f=0/\d=0/\c=0/\b=0/\a=0:=by
 obtain ⟨zb0,z⟩:=single (r:=m*x^11+l*x^10*y+k*x^9*y^2+j*x^8*y^3+i*x^7*y^4+h*x^6*y^5+g*x^5*y^6+f*x^4*y^7+d*x^3*y^8+c*x^2*y^9+b*x*y^10+a*y^11) e dy q 12 (by linear_combination eq)
 obtain ⟨zb1,z⟩:=single (r:=l*x^10+k*x^9*y+j*x^8*y^2+i*x^7*y^3+h*x^6*y^4+g*x^5*y^5+f*x^4*y^6+d*x^3*y^7+c*x^2*y^8+b*x*y^9+a*y^10) e dy s 11 (by linear_combination z)
 obtain ⟨zb2,z⟩:=single (r:=k*x^9+j*x^8*y+i*x^7*y^2+h*x^6*y^3+g*x^5*y^4+f*x^4*y^5+d*x^3*y^6+c*x^2*y^7+b*x*y^8+a*y^9) e dy t 10 (by linear_combination z)
 obtain ⟨zb3,z⟩:=single (r:=j*x^8+i*x^7*y+h*x^6*y^2+g*x^5*y^3+f*x^4*y^4+d*x^3*y^5+c*x^2*y^6+b*x*y^7+a*y^8) e dy v 9 (by linear_combination z)
 obtain ⟨zb4,z⟩:=single (r:=i*x^7+h*x^6*y+g*x^5*y^2+f*x^4*y^3+d*x^3*y^4+c*x^2*y^5+b*x*y^6+a*y^7) e dy w 8 (by linear_combination z)
 obtain ⟨zb5,z⟩:=single (r:=h*x^6+g*x^5*y+f*x^4*y^2+d*x^3*y^3+c*x^2*y^4+b*x*y^5+a*y^6) e dy aa 7 (by linear_combination z)
 obtain ⟨zb6,z⟩:=single (r:=g*x^5+f*x^4*y+d*x^3*y^2+c*x^2*y^3+b*x*y^4+a*y^5) e dy ab 6 (by linear_combination z)
 obtain ⟨zb7,z⟩:=single (r:=f*x^4+d*x^3*y+c*x^2*y^2+b*x*y^3+a*y^4) e dy ac 5 (by linear_combination z)
 obtain ⟨zb8,z⟩:=single (r:=d*x^3+c*x^2*y+b*x*y^2+a*y^3) e dy ad 4 (by linear_combination z)
 obtain ⟨zb9,z⟩:=single (r:=c*x^2+b*x*y+a*y^2) e dy ae 3 (by linear_combination z)
 obtain ⟨zb10,z⟩:=single (r:=b*x+a*y) e dy o 2 (by linear_combination z)
 obtain ⟨zb11,z⟩:=single (r:=a) e dy p 1 (by linear_combination z)
 exact ⟨zb0,zb1,zb2,zb3,zb4,zb5,zb6,zb7,zb8,zb9,zb10,zb11,z⟩
lemma uDc8 {a b c d e f g h i j k m n o p q r s t v w b0 b1 b2 b3 b4 b5 b6 x y:F[X]}(cp:IsCoprime y x)(aH:1600<max x.natDegree y.natDegree)(aa:a.natDegree<=800)(ab:b.natDegree<=800)(ac:c.natDegree<=800)(ad:d.natDegree<=800)(ae:e.natDegree<=800)(af:f.natDegree<=800)(ag:g.natDegree<=800)(ah:h.natDegree<=800)(ai:i.natDegree<=800)(aj:j.natDegree<=800)(ak:k.natDegree<=800)(al:m.natDegree<=800)(am:n.natDegree<=800)(an:o.natDegree<=800)(ao:p.natDegree<=800)(ap:q.natDegree<=800)(aq:r.natDegree<=800)(ar:s.natDegree<=800)(au:t.natDegree<=800)(av:v.natDegree<=800)(aw:w.natDegree<=800)(ax:b0.natDegree<=800)(ay:b1.natDegree<=800)(az:b2.natDegree<=800)(aA:b3.natDegree<=800)(aB:b4.natDegree<=800)(aC:b5.natDegree<=800)(aD:b6.natDegree<=800)(eq:sixth a b c d e f g x y*sixth b0 b1 b2 b3 b4 b5 b6 x y=sixth h i j k m n o x y*sixth p q r s t v w x y)(l:F[X]):
 sixth a b c d e f g l 1*sixth b0 b1 b2 b3 b4 b5 b6 l 1=sixth h i j k m n o l 1*sixth p q r s t v w l 1:=by
 unfold sixth at *;let q0:=(a*b0)-(h*p)
 have h0:q0.natDegree<=1600:=by
  unfold q0;exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add aa ax)) (natDegree_mul_le.trans (Nat.add_le_add ah ao)))
 let q1:=(a*b1+b*b0)-(h*q+i*p)
 have h1:q1.natDegree<=1600:=by
  unfold q1;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add aa ay)) (natDegree_mul_le.trans (Nat.add_le_add ab ax)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ah ap)) (natDegree_mul_le.trans (Nat.add_le_add ai ao)))))
 let q2:=(a*b2+b*b1+c*b0)-(h*r+i*q+j*p)
 have h2:q2.natDegree<=1600:=by
  unfold q2;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add aa az)) (natDegree_mul_le.trans (Nat.add_le_add ab ay)))) (natDegree_mul_le.trans (Nat.add_le_add ac ax)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ah aq)) (natDegree_mul_le.trans (Nat.add_le_add ai ap)))) (natDegree_mul_le.trans (Nat.add_le_add aj ao)))))
 let q3:=(a*b3+b*b2+c*b1+d*b0)-(h*s+i*r+j*q+k*p)
 have h3:q3.natDegree<=1600:=by
  unfold q3;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add aa aA)) (natDegree_mul_le.trans (Nat.add_le_add ab az)))) (natDegree_mul_le.trans (Nat.add_le_add ac ay)))) (natDegree_mul_le.trans (Nat.add_le_add ad ax)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ah ar)) (natDegree_mul_le.trans (Nat.add_le_add ai aq)))) (natDegree_mul_le.trans (Nat.add_le_add aj ap)))) (natDegree_mul_le.trans (Nat.add_le_add ak ao)))))
 let q4:=(a*b4+b*b3+c*b2+d*b1+e*b0)-(h*t+i*s+j*r+k*q+m*p)
 have h4:q4.natDegree<=1600:=by
  unfold q4;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add aa aB)) (natDegree_mul_le.trans (Nat.add_le_add ab aA)))) (natDegree_mul_le.trans (Nat.add_le_add ac az)))) (natDegree_mul_le.trans (Nat.add_le_add ad ay)))) (natDegree_mul_le.trans (Nat.add_le_add ae ax)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ah au)) (natDegree_mul_le.trans (Nat.add_le_add ai ar)))) (natDegree_mul_le.trans (Nat.add_le_add aj aq)))) (natDegree_mul_le.trans (Nat.add_le_add ak ap)))) (natDegree_mul_le.trans (Nat.add_le_add al ao)))))
 let q5:=(a*b5+b*b4+c*b3+d*b2+e*b1+f*b0)-(h*v+i*t+j*s+k*r+m*q+n*p)
 have h5:q5.natDegree<=1600:=by
  unfold q5;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add aa aC)) (natDegree_mul_le.trans (Nat.add_le_add ab aB)))) (natDegree_mul_le.trans (Nat.add_le_add ac aA)))) (natDegree_mul_le.trans (Nat.add_le_add ad az)))) (natDegree_mul_le.trans (Nat.add_le_add ae ay)))) (natDegree_mul_le.trans (Nat.add_le_add af ax)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ah av)) (natDegree_mul_le.trans (Nat.add_le_add ai au)))) (natDegree_mul_le.trans (Nat.add_le_add aj ar)))) (natDegree_mul_le.trans (Nat.add_le_add ak aq)))) (natDegree_mul_le.trans (Nat.add_le_add al ap)))) (natDegree_mul_le.trans (Nat.add_le_add am ao)))))
 let q6:=(a*b6+b*b5+c*b4+d*b3+e*b2+f*b1+g*b0)-(h*w+i*v+j*t+k*s+m*r+n*q+o*p)
 have h6:q6.natDegree<=1600:=by
  unfold q6;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add aa aD)) (natDegree_mul_le.trans (Nat.add_le_add ab aC)))) (natDegree_mul_le.trans (Nat.add_le_add ac aB)))) (natDegree_mul_le.trans (Nat.add_le_add ad aA)))) (natDegree_mul_le.trans (Nat.add_le_add ae az)))) (natDegree_mul_le.trans (Nat.add_le_add af ay)))) (natDegree_mul_le.trans (Nat.add_le_add ag ax)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ah aw)) (natDegree_mul_le.trans (Nat.add_le_add ai av)))) (natDegree_mul_le.trans (Nat.add_le_add aj au)))) (natDegree_mul_le.trans (Nat.add_le_add ak ar)))) (natDegree_mul_le.trans (Nat.add_le_add al aq)))) (natDegree_mul_le.trans (Nat.add_le_add am ap)))) (natDegree_mul_le.trans (Nat.add_le_add an ao)))))
 let q7:=(b*b6+c*b5+d*b4+e*b3+f*b2+g*b1)-(i*w+j*v+k*t+m*s+n*r+o*q)
 have h7:q7.natDegree<=1600:=by
  unfold q7;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ab aD)) (natDegree_mul_le.trans (Nat.add_le_add ac aC)))) (natDegree_mul_le.trans (Nat.add_le_add ad aB)))) (natDegree_mul_le.trans (Nat.add_le_add ae aA)))) (natDegree_mul_le.trans (Nat.add_le_add af az)))) (natDegree_mul_le.trans (Nat.add_le_add ag ay)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ai aw)) (natDegree_mul_le.trans (Nat.add_le_add aj av)))) (natDegree_mul_le.trans (Nat.add_le_add ak au)))) (natDegree_mul_le.trans (Nat.add_le_add al ar)))) (natDegree_mul_le.trans (Nat.add_le_add am aq)))) (natDegree_mul_le.trans (Nat.add_le_add an ap)))))
 let q8:=(c*b6+d*b5+e*b4+f*b3+g*b2)-(j*w+k*v+m*t+n*s+o*r)
 have h8:q8.natDegree<=1600:=by
  unfold q8;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ac aD)) (natDegree_mul_le.trans (Nat.add_le_add ad aC)))) (natDegree_mul_le.trans (Nat.add_le_add ae aB)))) (natDegree_mul_le.trans (Nat.add_le_add af aA)))) (natDegree_mul_le.trans (Nat.add_le_add ag az)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add aj aw)) (natDegree_mul_le.trans (Nat.add_le_add ak av)))) (natDegree_mul_le.trans (Nat.add_le_add al au)))) (natDegree_mul_le.trans (Nat.add_le_add am ar)))) (natDegree_mul_le.trans (Nat.add_le_add an aq)))))
 let q9:=(d*b6+e*b5+f*b4+g*b3)-(k*w+m*v+n*t+o*s)
 have h9:q9.natDegree<=1600:=by
  unfold q9;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ad aD)) (natDegree_mul_le.trans (Nat.add_le_add ae aC)))) (natDegree_mul_le.trans (Nat.add_le_add af aB)))) (natDegree_mul_le.trans (Nat.add_le_add ag aA)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ak aw)) (natDegree_mul_le.trans (Nat.add_le_add al av)))) (natDegree_mul_le.trans (Nat.add_le_add am au)))) (natDegree_mul_le.trans (Nat.add_le_add an ar)))))
 let aE:=(e*b6+f*b5+g*b4)-(m*w+n*v+o*t)
 have h10:aE.natDegree<=1600:=by
  unfold aE;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ae aD)) (natDegree_mul_le.trans (Nat.add_le_add af aC)))) (natDegree_mul_le.trans (Nat.add_le_add ag aB)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add al aw)) (natDegree_mul_le.trans (Nat.add_le_add am av)))) (natDegree_mul_le.trans (Nat.add_le_add an au)))))
 let aF:=(f*b6+g*b5)-(n*w+o*v)
 have h11:aF.natDegree<=1600:=by
  unfold aF;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add af aD)) (natDegree_mul_le.trans (Nat.add_le_add ag aC)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add am aw)) (natDegree_mul_le.trans (Nat.add_le_add an av)))))
 let aG:=(g*b6)-(o*w)
 have h12:aG.natDegree<=1600:=by
  unfold aG;exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ag aD)) (natDegree_mul_le.trans (Nat.add_le_add an aw)))
 have z:q0=0/\q1=0/\q2=0/\q3=0/\q4=0/\q5=0/\q6=0/\q7=0/\q8=0/\q9=0/\aE=0/\aF=0/\aG=0:=by
  rcases lt_max_iff.mp aH with u|u
  .obtain ⟨z12,z11,z10,z9,z8,z7,z6,z5,z4,z3,z2,z1,z0⟩:=separate cp.symm u h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 aE aF aG;linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12⟩
  apply separate cp u h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12;unfold q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 aE aF aG;linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12⟩:=z;unfold q0 at z0;unfold q1 at z1;unfold q2 at z2;unfold q3 at z3;unfold q4 at z4;unfold q5 at z5;unfold q6 at z6;unfold q7 at z7;unfold q8 at z8;unfold q9 at z9;unfold aE at z10;unfold aF at z11;unfold aG at z12;linear_combination l^12*z0+l^11*z1+l^10*z2+l^9*z3+l^8*z4+l^7*z5+l^6*z6+l^5*z7+l^4*z8+l^3*z9+l^2*z10+l*z11+z12
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 16500000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open uoI
private lemma pickIndex {b c d e f g j l:F[X]}(k:sixth b c d e f g j l 1≠0):
 ∃i:ℕ,sixth (residue 128 i b) (residue 128 i c) (residue 128 i d) (residue 128 i e) (residue 128 i f) (residue 128 i g) (residue 128 i j) l 1≠0:=by
 by_contra! h
 apply k;have a:=Finset.sum_eq_zero (s:=Finset.range 128) (fun i _=>h i)
 unfold sixth at a ⊢;simp only[Finset.sum_add_distrib,<-Finset.sum_mul,uBDj] at a;exact a
private lemma project {a b c d f g h j k l m n o q:F[X]} {i:ℕ}(p e:F[X])(x:residue 128 i a=Polynomial.X^i*j^128)(y:residue 128 i b=Polynomial.X^i*k^128)(z:residue 128 i c=Polynomial.X^i*l^128)(aa:residue 128 i d=Polynomial.X^i*m^128)(ab:residue 128 i f=Polynomial.X^i*n^128)(ac:residue 128 i g=Polynomial.X^i*o^128)(ad:residue 128 i h=Polynomial.X^i*q^128):
 residue 128 i (sixth a b c d f g h (p^128) (e^128))=
  Polynomial.X^i*sixth (j^128) (k^128) (l^128) (m^128) (n^128) (o^128) (q^128) (p^128) (e^128):=by
 have r (u:F[X]):(u^128)^2=(u^2)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have s (u:F[X]):(u^128)^3=(u^3)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have t (u:F[X]):(u^128)^4=(u^4)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have v (u:F[X]):(u^128)^5=(u^5)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have w (u:F[X]):(u^128)^6=(u^6)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 unfold sixth;rw[residue_add,residue_add,residue_add,residue_add,residue_add,residue_add,r p,r e,s p,s e,t p,t e,v p,v e,w p,w e,upO,upO,upO,upO,upO,upO,upO,upO,upO,upO,upO,upO,x,y,z,aa,ab,ac,ad];ring
lemma uDAT [PerfectRing F 2](η:BF64 →+* F) {a b c d f g j k m n o r s t p e:F[X]}(en:e≠0)(cp:IsCoprime (e^128) (p^128))(top:1600<max (p^128).natDegree (e^128).natDegree)(ab:a.natDegree<=800)(ac:b.natDegree<=800)(ad:c.natDegree<=800)(ae:d.natDegree<=800)(af:f.natDegree<=800)(ag:g.natDegree<=800)(ah:j.natDegree<=800)(ai:k.natDegree<=800)(aj:m.natDegree<=800)(ak:n.natDegree<=800)(al:o.natDegree<=800)(am:r.natDegree<=800)(an:s.natDegree<=800)(ao:t.natDegree<=800)(w:sixth a b c d f g j (linear η low5) 1≠0)(x:sixth a b c d f g j (p^128) (e^128)*(linear η top52)^128+
  sixth k m n o r s t (p^128) (e^128)=0)(ap:p*sixth a b c d f g j (linear η low5) 1=e*(linear η base52*sixth a b c d f g j (linear η low5) 1+
  sixth k m n o r s t (linear η low5) 1)):
 ∃i:ℕ,p.natDegree=e.natDegree+4*i /\ 0 < i:=by
 let l:=linear η low5;let y:=linear η base52;let h:=linear η top52;obtain ⟨i,hi⟩:=pickIndex w;obtain ⟨a0,ea0,da0⟩:=uoY i a;obtain ⟨a1,ea1,da1⟩:=uoY i b;obtain ⟨a2,ea2,da2⟩:=uoY i c;obtain ⟨a3,ea3,da3⟩:=uoY i d;obtain ⟨a4,ea4,da4⟩:=uoY i f;obtain ⟨a5,ea5,da5⟩:=uoY i g;obtain ⟨a6,ea6,da6⟩:=uoY i j;obtain ⟨b0,eb0,db0⟩:=uoY i k;obtain ⟨b1,eb1,db1⟩:=uoY i m;obtain ⟨b2,eb2,db2⟩:=uoY i n;obtain ⟨b3,eb3,db3⟩:=uoY i o;obtain ⟨b4,eb4,db4⟩:=uoY i r;obtain ⟨b5,eb5,db5⟩:=uoY i s;obtain ⟨b6,eb6,db6⟩:=uoY i t;let M:=sixth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (a5^128) (a6^128);let T:=sixth (b0^128) (b1^128) (b2^128) (b3^128) (b4^128) (b5^128) (b6^128)
 have mn:M l 1 ≠ 0:=by
  rw[ea0,ea1,ea2,ea3,ea4,ea5,ea6] at hi;intro v;apply hi;unfold M sixth at v;unfold sixth;unfold l at v;linear_combination Polynomial.X^i*v
 have up:M (p^128) (e^128)*h^128+T (p^128) (e^128)=0:=by
  have q:=congrArg (residue 128 i) x;have rz:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,upO,project _ _ ea0 ea1 ea2 ea3 ea4 ea5 ea6,project _ _ eb0 eb1 eb2 eb3 eb4 eb5 eb6,
    rz,mul_assoc,<-mul_add] at q
  exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have z:sixth a b c d f g j l 1*T l 1=sixth k m n o r s t l 1*M l 1:=by
  unfold M T
  apply uDc8 cp top ab ac ad ae af ag ah ai aj ak al am an ao
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
  unfold M T h at up
  linear_combination sixth a b c d f g j (p^128) (e^128)*up-
    sixth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (a5^128) (a6^128) (p^128) (e^128)*x
 have aa:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ w;change sixth a b c d f g j l 1*_= sixth a b c d f g j l 1*_;unfold l at z ⊢;unfold y;linear_combination M (linear η low5) 1*ap-e*z
 exact jump6 (basis η) (tail η) (sixthLayer (basis η) ⟨a0,rfl⟩ ⟨a1,rfl⟩ ⟨a2,rfl⟩ ⟨a3,rfl⟩ ⟨a4,rfl⟩ ⟨a5,rfl⟩ ⟨a6,rfl⟩)
  (sixthLayer (basis η) ⟨b0,rfl⟩ ⟨b1,rfl⟩ ⟨b2,rfl⟩ ⟨b3,rfl⟩ ⟨b4,rfl⟩ ⟨b5,rfl⟩ ⟨b6,rfl⟩) mn en aa
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 11500000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma trans6 (a b c d g h i l x z:F[X]):
 sixth a b c d g h i (l*z+x) z=
 sixth a b (a*l^2+b*l+c) d (a*l^4+d*l+g) (b*l^4+d*l^2+h)
   (sixth a b c d g h i l 1) x z:=by
 have e:(l*z+x)^2=(l*z)^2+x^2:=CharTwo.add_sq _ _
 have f:(l*z+x)^4=(l*z)^4+x^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,e,CharTwo.add_sq,pow_mul,pow_mul]
 unfold sixth
 rw[show (l*z+x)^6=(l*z+x)^4*(l*z+x)^2 by rw[<-pow_add],
   pow_succ (l*z+x) 4,f,pow_succ (l*z+x) 2,e]
 ring
private lemma back6 (a b c d g h i l:F[X]):
 sixth a b (a*l^2+b*l+c) d (a*l^4+d*l+g) (b*l^4+d*l^2+h)
   (sixth a b c d g h i l 1) l 1=i:=by
 have s:=trans6 a b c d g h i l l 1;rw[mul_one,CharTwo.add_self_eq_zero] at s
 simpa only [sixth,zero_pow (by decide:(6:ℕ)≠0),zero_pow (by decide:(5:ℕ)≠0),
  zero_pow (by decide:(4:ℕ)≠0),zero_pow (by decide:(3:ℕ)≠0),
  zero_pow (by decide:(2:ℕ)≠0),mul_zero,zero_mul,zero_add,one_pow,mul_one] using s.symm
private lemma along6 (a b c d g h i u v w r t m j x z y:F[X]):
 sixth (y*a+u) (y*b+v) (y*c+w) (y*d+r) (y*g+t) (y*h+m) (y*i+j) x z=
 y*sixth a b c d g h i x z+sixth u v w r t m j x z:=by
 unfold sixth;ring
private lemma dims6 {a b c d g h i l:F[X]}(e:l.natDegree=64)(o:a.natDegree<=286)(db:b.natDegree<=286)(p:c.natDegree<=286)(q:d.natDegree<=286)(r:g.natDegree<=286)(s:h.natDegree<=286)(t:i.natDegree<=286):
 a.natDegree<=670 /\ b.natDegree<=670 /\ (a*l^2+b*l+c).natDegree<=670 /\ d.natDegree<=670 /\
 (a*l^4+d*l+g).natDegree<=670 /\ (b*l^4+d*l^2+h).natDegree<=670 /\
 (sixth a b c d g h i l 1).natDegree<=670:=by
 have f:(l^2).natDegree=128:=by rw[natDegree_pow,e]
 have j:(l^3).natDegree=192:=by rw[natDegree_pow,e]
 have k:(l^4).natDegree=256:=by rw[natDegree_pow,e]
 have m:(l^5).natDegree=320:=by rw[natDegree_pow,e]
 have n:(l^6).natDegree=384:=by rw[natDegree_pow,e]
 refine ⟨by omega,by omega,?_,by omega,?_,?_,?_⟩
 .refine (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega))
  all_goals apply natDegree_mul_le.trans;omega
 .refine (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega))
  all_goals apply natDegree_mul_le.trans;omega
 .refine (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega))
  all_goals apply natDegree_mul_le.trans;omega
 simp only[sixth,one_pow,mul_one];apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)) ?_)) (by omega)
 all_goals apply natDegree_mul_le.trans;omega
lemma uBPW [PerfectRing F 2](η:BF64 →+* F)
 {a b c d g h i u v w r t m j p e:F[X]}(en:e≠0)(q:IsCoprime (e^128) (p^128))(top:1600<max (p^128).natDegree (e^128).natDegree)(x:a.natDegree<=286)(db:b.natDegree<=286)(z:c.natDegree<=286)(dd:d.natDegree<=286)(dg:g.natDegree<=286)(dh:h.natDegree<=286)(di:i.natDegree<=286)(du:u.natDegree<=286)(dv:v.natDegree<=286)(dw:w.natDegree<=286)(dr:r.natDegree<=286)(dt:t.natDegree<=286)(dm:m.natDegree<=286)(dj:j.natDegree<=286)(aa:i≠0)(n:linear η high5*sixth a b c d g h i (linear η low5*e^128+p^128) (e^128)+
  sixth u v w r t m j (linear η low5*e^128+p^128) (e^128)=0)(o:p*i=e*j):∃k:ℕ,p.natDegree=e.natDegree+4*k /\ 0 < k:=by
 let y:=linear η base52;let s:=basis η;have f:=dims6 s.dl x db z dd dg dh di;have l:=dims6 s.dl du dv dw dr dt dm dj
 have bound {a b:F[X]} (ha:a.natDegree<=670) (hb:b.natDegree<=670):
   (y*a+b).natDegree<=800:=by
  have dy:y.natDegree=64:=udv η base52 6 (by decide) (by decide +kernel)
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 apply uDAT η en q top
   (f.1.trans (by decide))
   (f.2.1.trans (by decide))
   (f.2.2.1.trans (by decide))
   (f.2.2.2.1.trans (by decide))
   (f.2.2.2.2.1.trans (by decide))
   (f.2.2.2.2.2.1.trans (by decide))
   (f.2.2.2.2.2.2.trans (by decide))
   (bound f.1 l.1)
   (bound f.2.1 l.2.1)
   (bound f.2.2.1 l.2.2.1)
   (bound f.2.2.2.1 l.2.2.2.1)
   (bound f.2.2.2.2.1 l.2.2.2.2.1)
   (bound f.2.2.2.2.2.1 l.2.2.2.2.2.1)
   (bound f.2.2.2.2.2.2 l.2.2.2.2.2.2)
 .rwa[back6]
 .rw[ukN.split η,trans6,trans6 u v w r t m j] at n
  rw[along6];unfold y;linear_combination n
 rw[along6,back6,back6];unfold y;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add];exact o
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 7200000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial R67
noncomputable section
variable {F:Type} [Field F]
private def band (d s n:ℕ)(x:F[X]):Prop:=
 x=0 \/ ∃i c:ℕ,i<=n /\ c<=286 /\ x.natDegree=d+i*s+c
private lemma top {d s n:ℕ}(j:286<s) {a b:F[X]}(f:a=0\/∃c:ℕ,c<=286/\a.natDegree=d+(n+1)*s+c)(e:band d s n b):band d s (n+1) (a+b):=by
 rcases f with eq|⟨c,hc,ea⟩
 .rw[eq,zero_add]
  rcases e with h|⟨i,v,hi,hv,eb⟩
  .exact .inl h
  exact .inr ⟨i,v,by omega,hv,eb⟩
 have g:b.natDegree<a.natDegree:=by
  rw[ea,Nat.succ_mul];rcases e with h|⟨i,v,hi,hv,eb⟩
  .rw[h,natDegree_zero];omega
  have:=Nat.mul_le_mul_right s hi;omega
 exact .inr ⟨n+1,c,le_rfl,hc,(natDegree_add_eq_left_of_natDegree_lt g).trans ea⟩
private lemma sizes6 {a b c d g h i u v:F[X]} {s:ℕ}(e:286<s)(un:u≠0)(f:v≠0)(q:u.natDegree=v.natDegree+s)(j:a.natDegree<=286)(db:b.natDegree<=286)(k:c.natDegree<=286)(l:d.natDegree<=286)(m:g.natDegree<=286)(o:h.natDegree<=286)(p:i.natDegree<=286):
 band (6*v.natDegree) s 6 (sixth a b c d g h i u v):=by
 unfold sixth;rw[add_assoc,add_assoc,add_assoc,add_assoc,add_assoc];apply top (n:=5) e
 .by_cases z:a=0
  .left;rw[z,zero_mul]
  right;refine ⟨_,j,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ un),natDegree_pow];lia
 apply top (n:=4) e
 .by_cases z:b=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) f,natDegree_mul z (pow_ne_zero _ un),natDegree_pow];lia
 apply top (n:=3) e
 .by_cases z:c=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,k,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) (pow_ne_zero _ f),natDegree_mul z (pow_ne_zero _ un),natDegree_pow,natDegree_pow];lia
 apply top (n:=2) e
 .by_cases z:d=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,l,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) (pow_ne_zero _ f),natDegree_mul z (pow_ne_zero _ un),natDegree_pow,natDegree_pow];lia
 apply top (n:=1) e
 .by_cases z:g=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,m,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) (pow_ne_zero _ f),natDegree_mul z (pow_ne_zero _ un),natDegree_pow,natDegree_pow];lia
 apply top (n:=0) e
 .by_cases z:h=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,o,?_⟩
  rw[natDegree_mul (mul_ne_zero z un) (pow_ne_zero _ f),natDegree_mul z un,natDegree_pow];lia
 by_cases z:i=0
 .left;rw[z,zero_mul]
 right;refine ⟨0,_,le_rfl,p,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ f),natDegree_pow];lia
private lemma clash6 {i m n d a b:ℕ}(g:1 <= i)(ui:i<=6)(h:m<=6)(j:n<=6)(e:a<=286)(f:b<=286)(c:16384+(d+m*(512*i)+a)=d+n*(512*i)+b):False:=by
 interval_cases i <;>lia
lemma avoid6 {a b c d g h i A B C D E e G u v H:F[X]}(un:u≠0)(r:v≠0)(y:IsCoprime u v)(l:H.natDegree=16384)(du:u.natDegree<=3392)(big:286<u.natDegree)(da:a.natDegree<=286)(db:b.natDegree<=286)(dc:c.natDegree<=286)(dd:d.natDegree<=286)(dg:g.natDegree<=286)(dh:h.natDegree<=286)(p:i.natDegree<=286)(dA:A.natDegree<=286)(dB:B.natDegree<=286)(dC:C.natDegree<=286)(dD:D.natDegree<=286)(dE:E.natDegree<=286)(s:e.natDegree<=286)(dG:G.natDegree<=286)(w:i≠0)(f:H*sixth a b c d g h i u v+sixth A B C D E e G u v=0)(t:∃k:ℕ,u.natDegree=v.natDegree+512*k/\0 < k):False:=by
 obtain ⟨k,dk,pos⟩:=t;have q:H≠0:=by intro z;rw[z,natDegree_zero] at l;omega
 have j:sixth a b c d g h i u v≠0:=by
  intro z;unfold sixth at z
  have x:u∣i:=(y.pow_right (n:=6)).dvd_of_dvd_mul_right
    ⟨-(a*u^5+b*u^4*v+c*u^3*v^2+d*u^2*v^3+g*u*v^4+h*v^5),by linear_combination z⟩
  exact (not_le.mpr big) ((natDegree_le_of_dvd x w).trans p)
 have zz:sixth A B C D E e G u v≠0:=by
  intro z;rw[z,add_zero] at f;exact mul_ne_zero q j f
 obtain ⟨m,aa,hm,ha,ta⟩:=(sizes6 (by omega:286<512*k) un r dk da db dc dd dg dh p).resolve_left j
 obtain ⟨n,bb,hn,hb,tb⟩:=(sizes6 (by omega:286<512*k) un r dk dA dB dC dD dE s dG).resolve_left zz
 have o:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left f);rw[natDegree_mul q j,natDegree_neg,l,ta,tb] at o;exact clash6 pos (by omega) hm hn ha hb o
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 7200000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial R67 ucw ukN
noncomputable section
variable {F:Type} [Field F]
private lemma gap68 {h x y:F[X]}(b:h.natDegree=16384)(dy:y.natDegree<=16383)(a:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have d:h≠0:=by intro z;rw[z,natDegree_zero] at b;omega
  have c:h*x= -y:=eq_neg_of_add_eq_zero_left a;have dd:=natDegree_mul d nz;rw[c,natDegree_neg] at dd;omega
 exact ⟨zx,by simpa[zx] using a⟩
def fifth (a b c d g h u v:F[X]):F[X]:=a*u^5+b*u^4*v+c*u^3*v^2+d*u^2*v^3+g*u*v^4+h*v^5
private lemma uAli {a b c d g u v:F[X]}(un:u≠0)(i:IsCoprime u v)(j:297<u.natDegree)(db:b.natDegree<=286)(l:c.natDegree<=286)(m:d.natDegree<=286)(o:g.natDegree<=286)(f:fourth a b c d g u v=0):a=0/\b=0/\c=0/\d=0/\g=0:=by
 unfold fourth at f
 have k:u∣g:=(i.pow_right (n:=4)).dvd_of_dvd_mul_right
  ⟨-(a*u^3+b*u^2*v+c*u*v^2+d*v^3),by linear_combination f⟩
 have h:g=0:=by
  by_contra nz
  exact (not_le.mpr j) ((natDegree_le_of_dvd k nz).trans (by omega))
 have e:cube a b c d u v=0:=by
  apply mul_right_cancel₀ un;unfold cube;rw[h] at f;linear_combination f
 obtain ⟨za,zb,zc,zd⟩:=uABy un i j (by omega) (by omega) (by omega) e
 exact ⟨za,zb,zc,zd,h⟩
private lemma uBFr {a b c d g h u v:F[X]}(un:u≠0)(j:IsCoprime u v)(k:297<u.natDegree)(db:b.natDegree<=286)(m:c.natDegree<=286)(o:d.natDegree<=286)(p:g.natDegree<=286)(q:h.natDegree<=286)(f:fifth a b c d g h u v=0):a=0/\b=0/\c=0/\d=0/\g=0/\h=0:=by
 unfold fifth at f
 have l:u∣h:=(j.pow_right (n:=5)).dvd_of_dvd_mul_right
  ⟨-(a*u^4+b*u^3*v+c*u^2*v^2+d*u*v^3+g*v^4),by linear_combination f⟩
 have i:h=0:=by
  by_contra nz
  exact (not_le.mpr k) ((natDegree_le_of_dvd l nz).trans (by omega))
 have e:fourth a b c d g u v=0:=by
  apply mul_right_cancel₀ un;unfold fourth;rw[i] at f;linear_combination f
 obtain ⟨za,zb,zc,zd,zg⟩:=uAli un j k db m o p e;exact ⟨za,zb,zc,zd,zg,i⟩
lemma pair4 {a b c d g A B C D E u v H:F[X]}(un:u≠0)(f:IsCoprime u v)(h:H.natDegree=16384)(s:u.natDegree<=3392)(big:297<u.natDegree)(t:v.natDegree<=3392)(r:a.natDegree<=286)(db:b.natDegree<=286)(m:c.natDegree<=286)(n:d.natDegree<=286)(o:g.natDegree<=286)(q:A.natDegree<=286)(i:B.natDegree<=286)(j:C.natDegree<=286)(k:D.natDegree<=286)(l:E.natDegree<=286)(p:H*fourth a b c d g u v+fourth A B C D E u v=0):
 a=0/\b=0/\c=0/\d=0/\g=0/\A=0/\B=0/\C=0/\D=0/\E=0:=by
 have cap:(fourth A B C D E u v).natDegree<=16383:=by
  unfold fourth;refine ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_))
  .apply natDegree_mul_le.trans
   rw[natDegree_pow];omega
  .apply natDegree_mul_le.trans
   have e:(B*u^3).natDegree<=B.natDegree+(u^3).natDegree:=natDegree_mul_le;rw[natDegree_pow] at e;omega
  .apply natDegree_mul_le.trans
   have e:(C*u^2).natDegree<=C.natDegree+(u^2).natDegree:=natDegree_mul_le;rw[natDegree_pow] at e;rw[natDegree_pow];omega
  .apply natDegree_mul_le.trans
   have e:(D*u).natDegree<=D.natDegree+(u).natDegree:=natDegree_mul_le;rw[natDegree_pow];omega
  .apply natDegree_mul_le.trans
   rw[natDegree_pow];omega
 obtain ⟨za0,zb0⟩:=gap68 h cap p;obtain ⟨za,zb,zc,zd,zg⟩:=uAli un f big db m n o za0;obtain ⟨zA,zB,zC,zD,zE⟩:=uAli un f big i j k l zb0;exact ⟨za,zb,zc,zd,zg,zA,zB,zC,zD,zE⟩
lemma pair5 {a b c d g h A B C D E f u v H:F[X]}(un:u≠0)(i:IsCoprime u v)(k:H.natDegree=16384)(y:u.natDegree<=2816)(big:297<u.natDegree)(z:v.natDegree<=2816)(x:a.natDegree<=286)(db:b.natDegree<=286)(p:c.natDegree<=286)(q:d.natDegree<=286)(r:g.natDegree<=286)(s:h.natDegree<=286)(w:A.natDegree<=286)(l:B.natDegree<=286)(m:C.natDegree<=286)(n:D.natDegree<=286)(o:E.natDegree<=286)(j:f.natDegree<=286)(t:H*fifth a b c d g h u v+fifth A B C D E f u v=0):
 a=0/\b=0/\c=0/\d=0/\g=0/\h=0/\A=0/\B=0/\C=0/\D=0/\E=0/\f=0:=by
 have cap:(fifth A B C D E f u v).natDegree<=16383:=by
  unfold fifth;refine ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)) ?_))
  .apply natDegree_mul_le.trans
   rw[natDegree_pow];omega
  .apply natDegree_mul_le.trans
   have e:(B*u^4).natDegree<=B.natDegree+(u^4).natDegree:=natDegree_mul_le;rw[natDegree_pow] at e;omega
  .apply natDegree_mul_le.trans
   have e:(C*u^3).natDegree<=C.natDegree+(u^3).natDegree:=natDegree_mul_le;rw[natDegree_pow] at e;rw[natDegree_pow];omega
  .apply natDegree_mul_le.trans
   have e:(D*u^2).natDegree<=D.natDegree+(u^2).natDegree:=natDegree_mul_le;rw[natDegree_pow] at e;rw[natDegree_pow];omega
  .apply natDegree_mul_le.trans
   have e:(E*u).natDegree<=E.natDegree+(u).natDegree:=natDegree_mul_le;rw[natDegree_pow];omega
  .apply natDegree_mul_le.trans
   rw[natDegree_pow];omega
 obtain ⟨za0,zb0⟩:=gap68 k cap t;obtain ⟨za,zb,zc,zd,zg,zh⟩:=uBFr un i big db p q r s za0;obtain ⟨zA,zB,zC,zD,zE,zF₁⟩:=uBFr un i big l m n o j zb0;exact ⟨za,zb,zc,zd,zg,zh,zA,zB,zC,zD,zE,zF₁⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 7200000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial R67 ucw ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
lemma uCb6 [PerfectRing F 2](η:BF64 →+* F) {S:Source F}
 {p b c d g h i B C D E j G:F[X]}(f:Frame S 128 16384 (linear η high5) (linear η low5) p)(lo:3264<=S.U.natDegree)(hi:S.U.natDegree<=3392)(db:b.natDegree<=286)(w:c.natDegree<=286)(x:d.natDegree<=286)(y:g.natDegree<=286)(dh:h.natDegree<=286)(di:i.natDegree<=286)(q:B.natDegree<=286)(r:C.natDegree<=286)(s:D.natDegree<=286)(t:E.natDegree<=286)(m:j.natDegree<=286)(dG:G.natDegree<=286)(l:linear η high5*fifth b c d g h i S.U (S.e^S.ℓ)+fifth B C D E j G S.U (S.e^S.ℓ)=0)(o:p*i=S.e*G):
 b=0/\c=0/\d=0/\g=0/\h=0/\i=0/\B=0/\C=0/\D=0/\E=0/\j=0/\G=0:=by
 let H:=linear η high5;let u:=S.U;let v:=S.e^S.ℓ;have vn:v≠0:=pow_ne_zero _ f.en;have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have tt:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have aa:H.natDegree=16384:=udv η high5 14 uhw.1 uhw.2;change H*fifth b c d g h i u v+fifth B C D E j G u v=0 at l
 by_cases z:i=0
 .have zG:G=0:=by rw[z,mul_zero] at o;exact (mul_eq_zero.mp o.symm).resolve_left f.en
  have ab:H*fourth b c d g h u v+fourth B C D E j u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un);unfold fifth at l;unfold fourth;rw[z,zG] at l;linear_combination l
  obtain ⟨zb,zc,zd,zg,zh,zB,zC,zD,zE,zF₁⟩:=pair4 (v:=v) f.un f.redU aa hi (by omega) (by omega)
    db w x y dh q r s t m ab
  exact ⟨zb,zc,zd,zg,zh,z,zB,zC,zD,zE,zF₁,zG⟩
 exfalso
 have cp:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm;rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a;exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have n:H*sixth 0 b c d g h i u v+sixth 0 B C D E j G u v=0:=by
  unfold fifth at l;unfold sixth;linear_combination v*l
 have tr:linear η high5*sixth 0 b c d g h i (linear η low5*S.e^128+p^128) (S.e^128)+
   sixth 0 B C D E j G (linear η low5*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at n;rwa[f.eu,f.len] at n
 obtain ⟨k,dk,pos⟩:=uBPW η f.en cp top (by simp) db w x y dh di (by simp) q r s t m dG z tr o
 exact avoid6 (v:=v) f.un vn f.redU aa (by omega) (by omega) (by simp) db w x y dh di (by simp) q r s t m dG
  z n ⟨k,by omega,pos⟩
lemma uCb7 [PerfectRing F 2](η:BF64 →+* F) {S:Source F}
 {p a b c d g h i A B C D E j G:F[X]}(f:Frame S 128 16384 (linear η high5) (linear η low5) p)(lo:2688<=S.U.natDegree)(hi:S.U.natDegree<=2816)(x:a.natDegree<=286)(db:b.natDegree<=286)(y:c.natDegree<=286)(dd:d.natDegree<=286)(dg:g.natDegree<=286)(dh:h.natDegree<=286)(di:i.natDegree<=286)(q:A.natDegree<=286)(r:B.natDegree<=286)(s:C.natDegree<=286)(t:D.natDegree<=286)(w:E.natDegree<=286)(m:j.natDegree<=286)(dG:G.natDegree<=286)(l:linear η high5*sixth a b c d g h i S.U (S.e^S.ℓ)+sixth A B C D E j G S.U (S.e^S.ℓ)=0)(o:p*i=S.e*G):
 a=0/\b=0/\c=0/\d=0/\g=0/\h=0/\i=0/\A=0/\B=0/\C=0/\D=0/\E=0/\j=0/\G=0:=by
 let H:=linear η high5;let u:=S.U;let v:=S.e^S.ℓ;have vn:v≠0:=pow_ne_zero _ f.en;have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have tt:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have aa:H.natDegree=16384:=udv η high5 14 uhw.1 uhw.2;change H*sixth a b c d g h i u v+sixth A B C D E j G u v=0 at l
 by_cases z:i=0
 .have zG:G=0:=by rw[z,mul_zero] at o;exact (mul_eq_zero.mp o.symm).resolve_left f.en
  have ab:H*fifth a b c d g h u v+fifth A B C D E j u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un);unfold sixth at l;unfold fifth;rw[z,zG] at l;linear_combination l
  obtain ⟨za,zb,zc,zd,zg,zh,zA,zB,zC,zD,zE,zF₁⟩:=pair5 (v:=v) f.un f.redU aa hi (by omega) (by omega)
    x db y dd dg dh q r s t w m ab
  exact ⟨za,zb,zc,zd,zg,zh,z,zA,zB,zC,zD,zE,zF₁,zG⟩
 exfalso
 have cp:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm;rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a;exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have n:H*sixth a b c d g h i u v+sixth A B C D E j G u v=0:=by
  exact l
 have tr:linear η high5*sixth a b c d g h i (linear η low5*S.e^128+p^128) (S.e^128)+
   sixth A B C D E j G (linear η low5*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at n;rwa[f.eu,f.len] at n
 obtain ⟨k,dk,pos⟩:=uBPW η f.en cp top x db y dd dg dh di q r s t w m dG z tr o
 exact avoid6 (v:=v) f.un vn f.redU aa (by omega) (by omega) x db y dd dg dh di q r s t w m dG
  z n ⟨k,by omega,pos⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}
open ucw Q68
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high5
local notation "loK" => linear ηK low5
private lemma uD01 (f:Frame S 128 16384 hiK loK p)(s:3264<=S.U.natDegree)(r:S.U.natDegree<=3392)(k:max S.e.natDegree p.natDegree<=26)
 {B:ℕ}(g:26+286<=B)(no:¬Witness S B)(w:Fin 6->Bool->K[X])(c:∀j i,(w j i).natDegree<=286)(d:(∑j:Fin 6,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(5-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ;change (∑j:Fin 6,(w j true+hiK*w j false)*v^j.val*S.U^(5-j.val))=0 at d;rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_four] at d
 change (w 0 true+hiK*w 0 false)*v^0*S.U^5+
  (w 1 true+hiK*w 1 false)*v^1*S.U^4+
  (w 2 true+hiK*w 2 false)*v^2*S.U^3+
  (w 3 true+hiK*w 3 false)*v^3*S.U^2+
  (w 4 true+hiK*w 4 false)*v^4*S.U^1+
  (w 5 true+hiK*w 5 false)*v^5*S.U^0=0 at d
 have h:S.U∣w 5 true+hiK*w 5 false:=by
  apply (f.redU.pow_right (n:=5)).dvd_of_dvd_mul_right
  refine ⟨-((w 0 true+hiK*w 0 false)*S.U^4+
   (w 1 true+hiK*w 1 false)*v*S.U^3+
   (w 2 true+hiK*w 2 false)*v^2*S.U^2+
   (w 3 true+hiK*w 3 false)*v^3*S.U+
   (w 4 true+hiK*w 4 false)*v^4),?_⟩
  change _*v^5=_;linear_combination d
 have o:p*w 5 false=S.e*w 5 true:=by
  let a:=w 5 true;let b:=w 5 false;have l:=c 5 true;have db:=c 5 false;change a.natDegree<=286 at l;change b.natDegree<=286 at db;change S.U∣a+hiK*b at h;have d:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have m:S.e*a-p*b=0:=by
   by_contra ne
   apply no;apply f.witness;refine ⟨1,by decide,_,ne,?_,?_⟩
   .rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans k) l).trans g))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans k) db).trans g))))
   intro R _ _ σ x y nil hJ hU _;rw[pow_one] at nil;rw[nil,add_zero,d];obtain ⟨z,hz⟩:=h;rw[hz];change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_;rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp m).symm
 have q:hiK*fifth (w 0 false) (w 1 false) (w 2 false) (w 3 false) (w 4 false) (w 5 false) S.U v+
   fifth (w 0 true) (w 1 true) (w 2 true) (w 3 true) (w 4 true) (w 5 true) S.U v=0:=by
  unfold fifth;linear_combination d
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11⟩:=uCb6 ηK f s r
   (c 0 false) (c 1 false) (c 2 false) (c 3 false) (c 4 false) (c 5 false)
   (c 0 true) (c 1 true) (c 2 true) (c 3 true) (c 4 true) (c 5 true) q o
 intro j i
 fin_cases j <;> cases i
 .exact z0
 .exact z6
 .exact z1
 .exact z7
 .exact z2
 .exact z8
 .exact z3
 .exact z9
 .exact z4
 .exact z10
 .exact z5
 .exact z11
lemma Frame.uCDE (f:Frame S 128 16384 hiK loK p)(lo:3264<=S.U.natDegree)(hi:S.U.natDegree<=3392)(k n c r B:ℕ)(ek:k<=286)(aa:n=5)(ec:c<=26)(a:max S.e.natDegree p.natDegree<=c)(b:26+286<=B)(l:0<r)(ab:r<=128)(high:16384+k+n*S.U.natDegree<(B+1)*r)(d:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 by_contra no
 have q:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans a),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have s:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ a
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact q;exact s
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have m:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact hd.le
  have o:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add m (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add o ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have h (u:Fin (n+1) × I->K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uD01 f lo hi (a.trans ec) b no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using d
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top h (by rwa[f.len]) nc
 exact no (f.witness ⟨r,l,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}
open ucw Q68
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high5
local notation "loK" => linear ηK low5
private lemma uD04 (f:Frame S 128 16384 hiK loK p)(s:2688<=S.U.natDegree)(r:S.U.natDegree<=2816)(k:max S.e.natDegree p.natDegree<=22)
 {B:ℕ}(g:22+286<=B)(no:¬Witness S B)(w:Fin 7->Bool->K[X])(c:∀j i,(w j i).natDegree<=286)(d:(∑j:Fin 7,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(6-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ;change (∑j:Fin 7,(w j true+hiK*w j false)*v^j.val*S.U^(6-j.val))=0 at d;rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_four] at d
 change (w 0 true+hiK*w 0 false)*v^0*S.U^6+
  (w 1 true+hiK*w 1 false)*v^1*S.U^5+
  (w 2 true+hiK*w 2 false)*v^2*S.U^4+
  (w 3 true+hiK*w 3 false)*v^3*S.U^3+
  (w 4 true+hiK*w 4 false)*v^4*S.U^2+
  (w 5 true+hiK*w 5 false)*v^5*S.U^1+
  (w 6 true+hiK*w 6 false)*v^6*S.U^0=0 at d
 have h:S.U∣w 6 true+hiK*w 6 false:=by
  apply (f.redU.pow_right (n:=6)).dvd_of_dvd_mul_right
  refine ⟨-((w 0 true+hiK*w 0 false)*S.U^5+
   (w 1 true+hiK*w 1 false)*v*S.U^4+
   (w 2 true+hiK*w 2 false)*v^2*S.U^3+
   (w 3 true+hiK*w 3 false)*v^3*S.U^2+
   (w 4 true+hiK*w 4 false)*v^4*S.U+
   (w 5 true+hiK*w 5 false)*v^5),?_⟩
  change _*v^6=_;linear_combination d
 have o:p*w 6 false=S.e*w 6 true:=by
  let a:=w 6 true;let b:=w 6 false;have l:=c 6 true;have db:=c 6 false;change a.natDegree<=286 at l;change b.natDegree<=286 at db;change S.U∣a+hiK*b at h;have d:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have m:S.e*a-p*b=0:=by
   by_contra ne
   apply no;apply f.witness;refine ⟨1,by decide,_,ne,?_,?_⟩
   .rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans k) l).trans g))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans k) db).trans g))))
   intro R _ _ σ x y nil hJ hU _;rw[pow_one] at nil;rw[nil,add_zero,d];obtain ⟨z,hz⟩:=h;rw[hz];change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_;rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp m).symm
 have q:hiK*sixth (w 0 false) (w 1 false) (w 2 false) (w 3 false) (w 4 false) (w 5 false) (w 6 false) S.U v+
   sixth (w 0 true) (w 1 true) (w 2 true) (w 3 true) (w 4 true) (w 5 true) (w 6 true) S.U v=0:=by
  unfold sixth;linear_combination d
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13⟩:=uCb7 ηK f s r
   (c 0 false) (c 1 false) (c 2 false) (c 3 false) (c 4 false) (c 5 false) (c 6 false)
   (c 0 true) (c 1 true) (c 2 true) (c 3 true) (c 4 true) (c 5 true) (c 6 true) q o
 intro j i
 fin_cases j <;> cases i
 .exact z0
 .exact z7
 .exact z1
 .exact z8
 .exact z2
 .exact z9
 .exact z3
 .exact z10
 .exact z4
 .exact z11
 .exact z5
 .exact z12
 .exact z6
 .exact z13
lemma Frame.uDPo (f:Frame S 128 16384 hiK loK p)(lo:2688<=S.U.natDegree)(hi:S.U.natDegree<=2816)(k n c r B:ℕ)(ek:k<=286)(aa:n=6)(ec:c<=22)(a:max S.e.natDegree p.natDegree<=c)(b:22+286<=B)(l:0<r)(ab:r<=128)(high:16384+k+n*S.U.natDegree<(B+1)*r)(d:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 by_contra no
 have q:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans a),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have s:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ a
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact q;exact s
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have m:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact hd.le
  have o:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add m (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add o ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have h (u:Fin (n+1) × I->K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uD04 f lo hi (a.trans ec) b no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using d
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top h (by rwa[f.len]) nc
 exact no (f.witness ⟨r,l,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}
open ucw
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high5
local notation "loK" => linear ηK low5
private lemma uCez (f:Frame S 128 16384 hiK loK p)(g:S.U.Separable)(i:2496<=S.U.natDegree)(h:S.U.natDegree<=2624):
 ∃ M:ℕ,Witness S M /\ 4*M<=3*S.U.natDegree:=by
 have b:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2;have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have a:max S.e.natDegree p.natDegree<=20:=by omega
 let M:=(16644+6*S.U.natDegree)/13
 have c:=f.u0e b 20 260 6 13 M a (by omega) (by omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16444+84*S.U.natDegree)/128
 have d:=f.ujm g b c 20 60 84 128 N a (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact ⟨N,d,by unfold N;omega⟩
private lemma uCe0 (f:Frame S 128 16384 hiK loK p)(d:S.U.Separable)(i:2688<=S.U.natDegree)(h:S.U.natDegree<=2816):
 ∃ M:ℕ,Witness S M /\ 4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2;have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have a:max S.e.natDegree p.natDegree<=22:=by omega
 let M:=(16670+6*S.U.natDegree)/13
 have b:=f.uDPo (by omega) (by omega) 286 6 22 13 M
   (by decide) rfl (by decide) a (by unfold M;omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16540+72*S.U.natDegree)/128
 have c:=f.ujm d g b 22 156 72 128 N a (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact ⟨N,c,by unfold N;omega⟩
private lemma uCe1 (f:Frame S 128 16384 hiK loK p)(g:S.U.Separable)(i:2880<=S.U.natDegree)(h:S.U.natDegree<=3136):
 ∃ M:ℕ,Witness S M /\ 4*M<=3*S.U.natDegree:=by
 have b:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2;have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have a:max S.e.natDegree p.natDegree<=24:=by omega
 let M:=(16648+5*S.U.natDegree)/11
 have c:=f.u0e b 24 264 5 11 M a (by omega) (by omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16440+90*S.U.natDegree)/128
 have d:=f.ujm g b c 24 56 90 128 N a (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact ⟨N,d,by unfold N;omega⟩
private lemma uCe2 (f:Frame S 128 16384 hiK loK p)(g:S.U.Separable)(i:3200<=S.U.natDegree)(h:S.U.natDegree<=3200):
 ∃ M:ℕ,Witness S M /\ 4*M<=3*S.U.natDegree:=by
 have b:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2;have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have a:max S.e.natDegree p.natDegree<=25:=by omega
 let M:=(16659+5*S.U.natDegree)/11
 have c:=f.u0e b 25 275 5 11 M a (by omega) (by omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16612+70*S.U.natDegree)/128
 have d:=f.ujm g b c 25 228 70 128 N a (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact ⟨N,d,by unfold N;omega⟩
private lemma uCe3 (f:Frame S 128 16384 hiK loK p)(d:S.U.Separable)(i:3264<=S.U.natDegree)(h:S.U.natDegree<=3392):
 ∃ M:ℕ,Witness S M /\ 4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2;have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have a:max S.e.natDegree p.natDegree<=26:=by omega
 let M:=(16670+5*S.U.natDegree)/11
 have b:=f.uCDE (by omega) (by omega) 286 5 26 11 M
   (by decide) rfl (by decide) a (by unfold M;omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16621+70*S.U.natDegree)/128
 have c:=f.ujm d g b 26 237 70 128 N a (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact ⟨N,c,by unfold N;omega⟩
private lemma uCe4 (f:Frame S 128 16384 hiK loK p)(g:S.U.Separable)(i:3456<=S.U.natDegree)(h:S.U.natDegree<=3904):
 ∃ M:ℕ,Witness S M /\ 4*M<=3*S.U.natDegree:=by
 have b:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2;have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have a:max S.e.natDegree p.natDegree<=30:=by omega
 let M:=(16654+4*S.U.natDegree)/9
 have c:=f.u0e b 30 270 4 9 M a (by omega) (by omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16452+91*S.U.natDegree)/128
 have d:=f.ujm g b c 30 68 91 128 N a (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact ⟨N,d,by unfold N;omega⟩
private lemma uCe5 (f:Frame S 128 16384 hiK loK p)(g:S.U.Separable)(i:3968<=S.U.natDegree)(h:S.U.natDegree<=3968):
 ∃ M:ℕ,Witness S M /\ 4*M<=3*S.U.natDegree:=by
 have b:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2;have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have a:max S.e.natDegree p.natDegree<=31:=by omega
 let M:=(16663+4*S.U.natDegree)/9
 have c:=f.u0e b 31 279 4 9 M a (by omega) (by omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16714+69*S.U.natDegree)/128
 have d:=f.ujm g b c 31 330 69 128 N a (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact ⟨N,d,by unfold N;omega⟩
private lemma uCe6 (f:Frame S 128 16384 hiK loK p)(d:S.U.Separable)(i:4032<=S.U.natDegree)(h:S.U.natDegree<=4224):
 ∃ M:ℕ,Witness S M /\ 4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2;have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have a:max S.e.natDegree p.natDegree<=33:=by omega
 let M:=(16681+4*S.U.natDegree)/9
 have b:=f.uCGT (by omega) (by omega) 297 4 33 9 M
   (by decide) rfl (by decide) a (by unfold M;omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16736+69*S.U.natDegree)/128
 have c:=f.ujm d g b 33 352 69 128 N a (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact ⟨N,c,by unfold N;omega⟩
private lemma uCe7 (f:Frame S 128 16384 hiK loK p)(g:S.U.Separable)(i:4288<=S.U.natDegree)(h:S.U.natDegree<=4416):
 ∃ M:ℕ,Witness S M /\ 4*M<=3*S.U.natDegree:=by
 have b:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2;have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have a:max S.e.natDegree p.natDegree<=34:=by omega
 let M:=(16622+3*S.U.natDegree)/7
 have c:=f.u0e b 34 238 3 7 M a (by omega) (by omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16459+92*S.U.natDegree)/128
 have d:=f.ujm g b c 34 75 92 128 N a (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact ⟨N,d,by unfold N;omega⟩
private lemma uCe8 (f:Frame S 128 16384 hiK loK p)(d:S.U.Separable)(i:4480<=S.U.natDegree)(h:S.U.natDegree<=7040):
 ∃ M:ℕ,Witness S M /\ 4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2;have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have a:max S.e.natDegree p.natDegree<=55:=by omega
 let M:=(16769+3*S.U.natDegree)/7
 have b:=f.uBjy (by omega) (by omega) 385 3 55 7 M
   (by decide) rfl (by decide) a (by unfold M;omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16544+85*S.U.natDegree)/128
 have c:=f.ujm d g b 55 160 85 128 N a (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact ⟨N,c,by unfold N;omega⟩
lemma Frame.uA8y (f:Frame S 128 16384 hiK loK p)(a:S.U.Separable)(c:2432<S.U.natDegree)(b:S.U.natDegree<=7040):
 ∃ M:ℕ,Witness S M /\ 4*M<=3*S.U.natDegree:=by
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 by_cases h0:S.U.natDegree<=2624
 .exact uCez f a (by omega) h0
 by_cases h1:S.U.natDegree<=2816
 .exact uCe0 f a (by omega) h1
 by_cases h2:S.U.natDegree<=3136
 .exact uCe1 f a (by omega) h2
 by_cases h3:S.U.natDegree<=3200
 .exact uCe2 f a (by omega) h3
 by_cases h4:S.U.natDegree<=3392
 .exact uCe3 f a (by omega) h4
 by_cases h5:S.U.natDegree<=3904
 .exact uCe4 f a (by omega) h5
 by_cases h6:S.U.natDegree<=3968
 .exact uCe5 f a (by omega) h6
 by_cases h7:S.U.natDegree<=4224
 .exact uCe6 f a (by omega) h7
 by_cases h8:S.U.natDegree<=4416
 .exact uCe7 f a (by omega) h8
 exact uCe8 f a (by omega) b
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
end UnitMidRange68
section UnitJLayer65
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}
open ucw J65
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high5
local notation "loK" => linear ηK low5
private lemma uD0v (f:Frame S 128 16384 hiK loK p)(s:5568<=S.U.natDegree)(r:S.U.natDegree<=8384)(k:max S.e.natDegree p.natDegree<=65)
 {B:ℕ}(g:65+325<=B)(no:¬Witness S B)(w:Fin 3->Bool->K[X])(c:∀j i,(w j i).natDegree<=325)(d:(∑j:Fin 3,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(2-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ;change (∑j:Fin 3,(w j true+hiK*w j false)*v^j.val*S.U^(2-j.val))=0 at d;rw[Fin.sum_univ_three] at d
 change (w 0 true+hiK*w 0 false)*v^0*S.U^2+
  (w 1 true+hiK*w 1 false)*v^1*S.U^1+(w 2 true+hiK*w 2 false)*v^2*S.U^0=0 at d
 have h:S.U∣w 2 true+hiK*w 2 false:=by
  apply (f.redU.pow_right (n:=2)).dvd_of_dvd_mul_right;refine ⟨-((w 0 true+hiK*w 0 false)*S.U+(w 1 true+hiK*w 1 false)*v),?_⟩;change _*v^2=_;linear_combination d
 have o:p*w 2 false=S.e*w 2 true:=by
  let a:=w 2 true;let b:=w 2 false;have l:=c 2 true;have db:=c 2 false;change a.natDegree<=325 at l;change b.natDegree<=325 at db;change S.U∣a+hiK*b at h;have d:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have m:S.e*a-p*b=0:=by
   by_contra ne
   apply no;apply f.witness;refine ⟨1,by decide,_,ne,?_,?_⟩
   .rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans k) l).trans g))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans k) db).trans g))))
   intro R _ _ σ x y nil hJ hU _;rw[pow_one] at nil;rw[nil,add_zero,d];obtain ⟨z,hz⟩:=h;rw[hz];change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_;rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp m).symm
 have q:hiK*form65 (w 0 false) (w 1 false) (w 2 false) S.U v+
   form65 (w 0 true) (w 1 true) (w 2 true) S.U v=0:=by
  unfold form65;linear_combination d
 obtain ⟨z0,z1,z2,z3,z4,z5⟩:=uBgt ηK f s r (c 0 false) (c 1 false) (c 2 false)
   (c 0 true) (c 1 true) (c 2 true) q o
 intro j i
 fin_cases j <;> cases i
 .exact z0
 .exact z3
 .exact z1
 .exact z4
 .exact z2
 .exact z5
lemma Frame.uAu3 (f:Frame S 128 16384 hiK loK p)(lo:5568<=S.U.natDegree)(hi:S.U.natDegree<=8384)(k n c r B:ℕ)(ek:k<=325)(aa:n=2)(ec:c<=65)(a:max S.e.natDegree p.natDegree<=c)(b:65+325<=B)(l:0<r)(ab:r<=128)(high:16384+k+n*S.U.natDegree<(B+1)*r)(d:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 by_contra no
 have q:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans a),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have s:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ a
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact q;exact s
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have m:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact hd.le
  have o:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add m (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add o ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have h (u:Fin (n+1) × I->K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uD0v f lo hi (a.trans ec) b no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using d
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top h (by rwa[f.len]) nc
 exact no (f.witness ⟨r,l,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJLayer65
section UnitJClose53
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace u1Z
variable {F:Type} [Field F] [CharP F 2] {S:Source F}
variable {a b c P D:ℕ} {p q h l:F[X]}
private lemma plain (g:Packed S a b c p)(e:S.e.natDegree=0)(d:S.e≠0):
  Packed S 0 0 c p:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e;have h:z≠0:=by intro f;apply d;rw[<-hz,f,map_zero]
 obtain ⟨W,dw,hw⟩:=g;refine ⟨C (C ((z^a)⁻¹*z^b))*W,(natDegree_C_mul_le _ _).trans dw,?_⟩;intro R _ _ σ x y nil hJ hU he;have v:=hw R σ x y nil hJ hU he;rw[<-hz,eval₂_C] at v
 rw[pow_zero,one_mul,one_mul,map_mul,see_scalar,map_mul,map_pow,mul_assoc,<-v,
  <-map_pow,<-mul_assoc,<-map_mul,inv_mul_cancel₀ (pow_ne_zero _ h),map_one,one_mul]
private lemma axis (b:Packed S 0 0 c p) {n:ℕ}(a:p.natDegree=n)(e:0<n):
  Axis S 0 0 c 0 n:=by
 have d:p≠0:=by intro z;rw[z,natDegree_zero] at a;omega
 exact ⟨⟨1,one_ne_zero,natDegree_one,by simpa using (Packed.const S 1).raise (Nat.zero_le c)⟩,
     ⟨p,d,by omega,b⟩⟩
private lemma trim {n:ℕ}(a:q.coeff n≠0)(p:F[X]):
  ∃ z:F,(p+C z*q).coeff n=0:=by
 exact ⟨-p.coeff n/q.coeff n,by rw[coeff_add,coeff_C_mul,div_mul_cancel₀ _ a,add_neg_cancel]⟩
private lemma topHit {n:ℕ}(b:p.natDegree=n)(a:0<n):p.coeff n≠0:=by
 subst n;apply leadingCoeff_ne_zero.mpr;intro z;rw[z,natDegree_zero] at a;omega
private lemma powHit (p:F[X])(r j:ℕ)(a:p.coeff r≠0):
  (p^(2^j)).coeff (r*2^j)≠0:=by
 have c:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm;rw[c,sum_pow_char_pow,finsetSum_coeff,Finset.sum_eq_single r]
 .rw[monomial_pow,coeff_monomial,Finsupp.single_eq_same]
  exact pow_ne_zero _ a
 .intro x _ nx
  have b:x*2^j≠r*2^j:=fun h=>nx (Nat.eq_of_mul_eq_mul_right (by positivity) h)
  rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne b.symm]
 exact fun h=>False.elim (h (mem_support_iff.mpr a))
private lemma jbit (f:Frame S P D h l p)(e:S.e.natDegree=0)(sp:Sparse h) {j:ℕ}(b:p.natDegree<j)(a:S.J.coeff j≠0):∃ k,j=2^k:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e;rw[f.ej,<-hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt b,add_zero] at a;exact sp j (by omega) (left_ne_zero_of_mul a)
private lemma jhit (f:Frame S P D h l p)(e:S.e.natDegree=0)
  {j:ℕ}(b:p.natDegree<j)(c:h.coeff j≠0):S.J.coeff j≠0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e;have d:z≠0:=by intro a;apply f.en;rw[<-hz,a,map_zero]
 rw[f.ej,<-hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt b,add_zero];exact mul_ne_zero c d
private lemma ubit (f:Frame S P D h l p)(e:S.e.natDegree=0)
  {i:ℕ}(a:P=2^i) {j:ℕ}(d:l.natDegree<j)(b:S.U.coeff j≠0):P∣j:=by
 have c:(l*S.e^S.ℓ).natDegree<j:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt c,zero_add,f.len,a] at b;obtain ⟨k,hk,_⟩:=uiL _ _ _ b;exact ⟨k,by rw[a,hk,Nat.mul_comm]⟩
private lemma uhit (f:Frame S P D h l p)(e:S.e.natDegree=0)
  {i:ℕ}(a:P=2^i)(d:l.natDegree<3*P)(c:p.coeff 3≠0):S.U.coeff (3*P)≠0:=by
 have b:(l*S.e^S.ℓ).natDegree<3*P:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt b,zero_add,f.len,a];exact powHit p 3 i c
private lemma uA8f {x y:F[X]}(dy:y.natDegree=4096)(g:x.natDegree=4096)(d:Packed S 0 0 8 x)(e:Packed S 0 0 8 y)(f:∀ j,2048<j->x.coeff j≠0->j=3072\/j=4096)(a:∀ j,2048<j->y.coeff j≠0->j=4096)(b:x.coeff 3072≠0):
  ∃ w:F[X],w.natDegree=3072/\Packed S 0 0 8 w /\
   ∀ j,2048<j->w.coeff j≠0->j=3072:=by
 obtain ⟨z,cancel⟩:=trim (topHit dy (by decide)) x
 let w:=x+C z*y
 have sp:∀ j,2048<j->w.coeff j≠0->j=3072:=by
  intro j lo nz;have c:j≠4096:=by intro h;subst j;exact nz cancel
  by_contra bad
  have zx:x.coeff j=0:=by by_contra h;rcases f j lo h with k|k<;>omega
  have zy:y.coeff j=0:=by by_contra h;exact c (a j lo h)
  apply nz;rw[show w=x+C z*y from rfl,coeff_add,coeff_C_mul,zx,zy,mul_zero,add_zero]
 refine ⟨w,le_antisymm ?_ ?_,d.add (e.scale z),sp⟩
 .apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra h
  have:=sp j (by omega) h
  omega
 apply le_natDegree_of_ne_zero;have zy:y.coeff 3072=0:=by by_contra h;have:=a _ (by decide) h;omega
 unfold w;rw[coeff_add,coeff_C_mul,zy,mul_zero,add_zero];exact b
private lemma cubetop {x:F[X]}(b:x.natDegree=2048)(g:ℕ)(a:∀ j,g<j->x.coeff j≠0->j=2048)(i:ℕ)(c:2*g+2048< i)(d:4096<= i):
  (x^3).coeff i=(x^2).coeff 4096*x.coeff (i-4096):=by
 rw[pow_succ,coeff_mul,Finset.sum_eq_single (4096,i-4096)]
 .rintro ⟨j,k⟩ mem ne
  have eq:j+k=i:=Finset.mem_antidiagonal.mp mem;change (x^2).coeff j*x.coeff k=0
  by_contra hn
  have e:k<=x.natDegree:=le_natDegree_of_ne_zero (right_ne_zero_of_mul hn);obtain ⟨u,hu,nu⟩:=uiL x 1 j (left_ne_zero_of_mul hn);have top:=a u (by omega) nu
  exact ne (Prod.ext (by dsimp;omega) (by dsimp;omega))
 exact fun h=>False.elim (h (Finset.mem_antidiagonal.mpr (by dsimp;omega)))
private lemma y2top {y:F[X]}(a:∀ j,2048<j->y.coeff j≠0->j=3072)(i:ℕ)(b:4096< i)(c:i≠6144):(y^2).coeff i=0:=by
 by_contra hn
 obtain ⟨k,hk,nk⟩:=uiL y 1 i hn;have:=a k (by omega) nk
 omega
private lemma front {x y:F[X]}(a:x.natDegree=2048)(dy:y.natDegree=3072)(e:∀ j,2048<j->y.coeff j≠0->j=3072)(b:Packed S 0 0 4 x)(c:Packed S 0 0 8 y)(g:ℕ)(d:∀ j,g<j->x.coeff j≠0->j=2048):
  ∃ w:F[X],Packed S 0 0 16 w/\w.natDegree<6144 /\
   ∀ j,4096<j->j<6144->2*g+2048<j->
    w.coeff j=(x^2).coeff 4096*x.coeff (j-4096):=by
 have dt:(y^2).natDegree=6144:=by norm_num[natDegree_pow,dy]
 obtain ⟨z,cancel⟩:=trim (topHit dt (by decide)) (x^3)
 refine ⟨x^3+C z*y^2,((b.pow 3).raise (by decide)).add ((c.pow 2).scale z),?_,?_⟩
 .have bound:(x^3+C z*y^2).natDegree<=6144:=by
   apply (natDegree_add_le _ _).trans;apply max_le
   .norm_num[natDegree_pow,a]
   exact (natDegree_C_mul_le _ _).trans dt.le
  exact lt_of_le_of_ne bound (fun h=>topHit h (by decide) cancel)
 intro i lo hi st;rw[coeff_add,coeff_C_mul,y2top e i lo hi.ne,mul_zero,add_zero,cubetop a g d i st lo.le]
private lemma firstMix {x y:F[X]}(a:x.natDegree=2048)(dy:y.natDegree=3072)(e:Packed S 0 0 4 x)(f:Packed S 0 0 8 y)(b:∀ j,1536<j->x.coeff j≠0->j=2048)(c:x.coeff 1536≠0)(g:∀ j,2048<j->y.coeff j≠0->j=3072):
  Axis S 0 0 16 0 5632:=by
 obtain ⟨w,pw,dw,top⟩:=front a dy g e f 1536 b;apply axis pw _ (by decide)
 apply le_antisymm
 .apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases i:6144<=j
  .exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw[top j (by omega) (by omega) (by omega)]
  have no:x.coeff (j-4096)=0:=by
   by_contra h
   have:=b _ (by omega) h
   omega
  rw[no,mul_zero]
 apply le_natDegree_of_ne_zero;rw[top 5632 (by decide) (by decide) (by decide)]
 have d:(x^2).natDegree=4096:=by norm_num[natDegree_pow,a]
 exact mul_ne_zero (topHit d (by decide)) c
private lemma secondMix {x y:F[X]}(c:x.natDegree=2048)(dy:y.natDegree=3072)(k:Packed S 0 0 4 x)(l:Packed S 0 0 8 y)(m:∀ j,512<j->x.coeff j≠0->j=1024\/j=2048)(p:x.coeff 512≠0)(n:∀ j,2048<j->y.coeff j≠0->j=3072):
  Axis S 0 0 16 0 4608:=by
 have g:∀ j,1024<j->x.coeff j≠0->j=2048:=by
  intro j lo nz;exact (m j (by omega) nz).resolve_left (by omega)
 obtain ⟨w,pw,dw,top⟩:=front c dy n k l 1024 g
 have dt:(x*y).natDegree=5120:=by
  have r:x≠0:=by intro h;rw[h,natDegree_zero] at c;omega
  have yn:y≠0:=by intro h;rw[h,natDegree_zero] at dy;omega
  norm_num[natDegree_mul r yn,c,dy]
 obtain ⟨z,cancel⟩:=trim (topHit dt (by decide)) w
 have f (i:ℕ) (lo:4096< i) (avoid:i≠5120):(x*y).coeff i=0:=by
  rw[coeff_mul];apply Finset.sum_eq_zero;rintro ⟨a,b⟩ mem;have e:a+b=i:=Finset.mem_antidiagonal.mp mem;change x.coeff a*y.coeff b=0
  by_contra hn
  have xa:x.coeff a≠0:=left_ne_zero_of_mul hn;have o:y.coeff b≠0:=right_ne_zero_of_mul hn;have s:=le_natDegree_of_ne_zero xa;have db:=le_natDegree_of_ne_zero o;have:=g a (by omega) xa
  have:=n b (by omega) o
  omega
 have q:Packed S 0 0 16 (w+C z*(x*y)):=pw.add (((k.mul l).scale z).raise (by decide))
 apply axis q _ (by decide)
 apply le_antisymm
 .apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases eq:j=5120
  .subst j;exact cancel
  rw[coeff_add,coeff_C_mul,f j (by omega) eq,mul_zero,add_zero]
  by_cases hi:6144<=j
  .exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw[top j (by omega) (by omega) (by omega)]
  have no:x.coeff (j-4096)=0:=by
   by_contra h
   have:=m _ (by omega) h
   omega
  rw[no,mul_zero]
 apply le_natDegree_of_ne_zero
 rw[coeff_add,coeff_C_mul,f 4608 (by decide) (by decide),mul_zero,add_zero,
  top 4608 (by decide) (by decide) (by decide)]
 have d:(x^2).natDegree=4096:=by norm_num[natDegree_pow,c]
 exact mul_ne_zero (topHit d (by decide)) p
private def u6O (i:Fin 24):ℕ:=
 if i.val=0 then 0 else if i.val=1 then 4 else if i.val=2 then 6 else
 if i.val=3 then 8 else if i.val=4 then 9 else if i.val=5 then 10 else i.val+6
private lemma uBVx (u:Axis S 0 0 4 0 2048)(v:Axis S 0 0 8 0 3072)(w:Axis S 0 0 16 0 4608)(i:Fin 24):Offers S 0 0 36 (512*u6O i):=by
 fin_cases i
 .exact (Offers.mul (Offers.mul (u.2.pow 0) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 1) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 0) (v.2.pow 1)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 2) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 0) (v.2.pow 0)) (w.2.pow 1)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 1) (v.2.pow 1)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 3) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 1) (v.2.pow 0)) (w.2.pow 1)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 2) (v.2.pow 1)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 0) (v.2.pow 1)) (w.2.pow 1)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 4) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 2) (v.2.pow 0)) (w.2.pow 1)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 3) (v.2.pow 1)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 1) (v.2.pow 1)) (w.2.pow 1)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 5) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 3) (v.2.pow 0)) (w.2.pow 1)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 4) (v.2.pow 1)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 2) (v.2.pow 1)) (w.2.pow 1)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 6) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 4) (v.2.pow 0)) (w.2.pow 1)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 5) (v.2.pow 1)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 3) (v.2.pow 1)) (w.2.pow 1)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 7) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 .exact (Offers.mul (Offers.mul (u.2.pow 5) (v.2.pow 0)) (w.2.pow 1)).raise (by decide)
private lemma grid73 (u:Axis S 0 0 4 0 2048)(v:Axis S 0 0 8 0 3072)(w:Axis S 0 0 16 0 4608)(e:22<=S.ℓ):Cut S 698:=by
 let a (i:Fin 24 × Fin 512):ℕ:=512*u6O i.1+i.2.val
 have c (i:Fin 24 × Fin 512):Offers S 0 0 547 (a i):=
  ((uBVx u v w i.1).shift i.2.val).raise (by omega)
 have uniq:∀ i j:Fin 24,u6O i=u6O j→i=j:=by decide +kernel
 have d:∀ i:Fin 24,u6O i<=29:=by decide +kernel
 apply schedule a c 22 698 (by decide) e
 .rintro ⟨i,k⟩ ⟨j,l⟩ eq
  change 512*u6O i+k.val=512*u6O j+l.val at eq;have f:=uniq i j (by omega)
  have g:k=l:=Fin.ext (by omega)
  rw[f,g]
 .intro z
  have b:=d z.1;unfold a;omega
 .simp [Fintype.card_prod]
private lemma uCMv (u:Axis S 0 512 0 (512*0) 2048)(v:Axis S 0 0 8 0 3072)(w:Axis S 0 0 16 0 5632)(a:489<=S.ℓ):Cut S 550:=by
 apply grid u v w 127 1 1 510 489 _ (by decide) a
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;have b:4*i.val+6*j.val+11*k.val=4*i'.val+6*j'.val+11*k'.val:=by lia
  ext<;>dsimp only<;>lia
 .decide
 .decide
private lemma powerWindow (j:ℕ)(g:j<=4096)(f:512<j)(e:∃ k,j=2^k):
  j=1024\/j=2048\/j=4096:=by
 by_cases a:j<1024
 .exact False.elim (power_gap 9 j f a e)
 by_cases b:j=1024
 .exact .inl b
 by_cases c:j<2048
 .exact False.elim (power_gap 10 j (by omega) c e)
 by_cases d:j=2048
 .exact .inr (.inl d)
 by_cases z:j=4096
 .exact .inr (.inr z)
 exact False.elim (power_gap 11 j (by omega) (by omega) e)
private lemma bitSquare (a:p.natDegree=2048)(sp:∀ j,1024<j→p.coeff j≠0->j=2048) :
  ∀ j,2048<j->(p^2).coeff j≠0->j=4096:=by
 intro j lo nz;obtain ⟨k,hk,nk⟩:=uiL p 1 j nz;have:=sp _ (by omega) nk
 omega
lemma cut83 (η:BF64 →+* F)(f:Frame S 1024 2048 (linear η high8) (linear η low8) p)(e:S.e.natDegree=0)(l:p.natDegree=3):Cut S 698:=by
 have a:S.J.natDegree=2048:=by rw[f.jd,e,zero_add]
 have dy:S.U.natDegree=3072:=by
  have t:=f.top;omega
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=4) (by omega)
 have x:=plain pack e f.en;have y:Packed S 0 0 8 S.U:=(plain pu e f.en).raise (by decide)
 have g:∀ j,512<j->S.J.coeff j≠0->j=1024\/j=2048:=by
  intro j hj ne;have b:=le_natDegree_of_ne_zero ne;have h:=jbit f e (ueW η high8) (by omega) ne
  have:=powerWindow j (by omega) hj h
  omega
 have d:S.J.coeff 512≠0:=by
  apply jhit f e (by omega)
  rw[show (512:ℕ)=2^9 by decide,uek]
  exact (map_ne_zero η).mpr (by decide +kernel)
 have k:∀ j,2048<j->S.U.coeff j≠0->j=3072:=by
  intro j hj ne;have b:=le_natDegree_of_ne_zero ne;have lo: (linear η low8).natDegree<=512:=ujC η _ 9 (by decide)
  have:=ubit f e (i:=10) (by decide) (by omega) ne
  omega
 exact grid73 (axis x a (by decide)) (axis y dy (by decide))
  (secondMix a dy x y g d k) (by rw[f.len];decide)
lemma cut84 (η:BF64 →+* F)(f:Frame S 1024 2048 (linear η high8) (linear η low8) p)(e:S.e.natDegree=0)(o:p.natDegree=4)(l:p.coeff 3≠0):Cut S 698:=by
 have a:S.J.natDegree=2048:=by rw[f.jd,e,zero_add]
 have dy:S.U.natDegree=4096:=by have t:=f.top;omega
 have m:(S.J^2).natDegree=4096:=by norm_num[natDegree_pow,a]
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=4) (by omega)
 have x:=plain pack e f.en;have y:Packed S 0 0 8 S.U:=(plain pu e f.en).raise (by decide)
 have k:∀ j,1024<j->S.J.coeff j≠0->j=2048:=by
  intro j hj ne;have b:=le_natDegree_of_ne_zero ne;have h:=jbit f e (ueW η high8) (by omega) ne
  have:=powerWindow j (by omega) (by omega) h
  omega
 have lo:(linear η low8).natDegree<=512:=ujC η _ 9 (by decide)
 have n:∀ j,2048<j->S.U.coeff j≠0->j=3072\/j=4096:=by
  intro j hj ne;have b:=le_natDegree_of_ne_zero ne;have:=ubit f e (i:=10) (by decide) (by omega) ne
  omega
 have g:S.U.coeff 3072≠0:=uhit f e (i:=10) (by decide) (by omega) l
 obtain ⟨v,dv,pv,sv⟩:=uA8f m dy y (x.pow 2) n (bitSquare a k) g
 have sx:∀ j,512<j->S.J.coeff j≠0->j=1024\/j=2048:=by
  intro j hj ne;have b:=le_natDegree_of_ne_zero ne;have h:=jbit f e (ueW η high8) (by omega) ne
  have:=powerWindow j (by omega) hj h
  omega
 have d:S.J.coeff 512≠0:=by
  apply jhit f e (by omega)
  rw[show (512:ℕ)=2^9 by decide,uek]
  exact (map_ne_zero η).mpr (by decide +kernel)
 exact grid73 (axis x a (by decide)) (axis pv dv (by decide))
  (secondMix a dv x pv sx d sv) (by rw[f.len];decide)
private lemma prod70 {x y:F[X]} {m n i g k:ℕ}(r:x.natDegree=m)(dy:y.natDegree=n)(f:∀ j,g<j->x.coeff j≠0->j=m)(l:∀ j,k<j->y.coeff j≠0->j=n)(s:g+n < i)(t:k+m < i)(e:(x*y).coeff i≠0):i=m+n:=by
 by_contra no
 apply e;rw[coeff_mul];apply Finset.sum_eq_zero;rintro ⟨a,b⟩ mem;have eq:a+b=i:=Finset.mem_antidiagonal.mp mem;change x.coeff a*y.coeff b=0
 by_contra h
 have c:=left_ne_zero_of_mul h;have d:=right_ne_zero_of_mul h;have q:=le_natDegree_of_ne_zero c;have db:=le_natDegree_of_ne_zero d;have o:=f a (by omega) c
 have p:=l b (by omega) d
 omega
private lemma peel70 {x y:F[X]} {D:ℕ} {B:ℕ->Prop}(d:Packed S 0 0 24 x)(e:Packed S 0 0 24 y)(dy:y.natDegree=D)(i:8448<D)(f:∀ j,8448<j->x.coeff j≠0->j=D\/B j)(c:∀ j,8448<=j->y.coeff j≠0->j=D)(g:x.coeff 8448≠0):
 ∃ v:F[X],Packed S 0 0 24 v /\ v.coeff 8448≠0 /\ ∀ j,8448<j->v.coeff j≠0->B j:=by
 obtain ⟨z,cancel⟩:=trim (topHit dy (by omega)) x
 refine ⟨x+C z*y,d.add (e.scale z),?_,?_⟩
 .have a:y.coeff 8448=0:=by by_contra n;have:=c 8448 (by decide) n;omega
  rwa[coeff_add,coeff_C_mul,a,mul_zero,add_zero]
 intro j ho nz;have b:j≠D:=by intro h;subst j;exact nz cancel
 have a:y.coeff j=0:=by by_contra n;exact b (c j (by omega) n)
 rw[coeff_add,coeff_C_mul,a,mul_zero,add_zero] at nz;exact (f j ho nz).resolve_left b
private lemma cube70 (x:F[X])(b:x.natDegree=4096)(a:∀ j,2048<j->x.coeff j≠0->j=4096)(i:ℕ)(c:8448 <= i):
 (x^3).coeff i=(x^2).coeff 8192*x.coeff (i-8192):=by
 rw[pow_succ,coeff_mul,Finset.sum_eq_single (8192,i-8192)]
 .rintro ⟨j,k⟩ mem ne
  have eq:j+k=i:=Finset.mem_antidiagonal.mp mem;change (x^2).coeff j*x.coeff k=0
  by_contra hn
  have d:k<=x.natDegree:=le_natDegree_of_ne_zero (right_ne_zero_of_mul hn);obtain ⟨u,hu,nu⟩:=uiL x 1 j (left_ne_zero_of_mul hn);have top:=a u (by omega) nu
  exact ne (Prod.ext (by dsimp;omega) (by dsimp;omega))
 exact fun h=>False.elim (h (Finset.mem_antidiagonal.mpr (by dsimp;omega)))
private lemma uCM2 (u:Axis S 0 512 0 (512*0) 1536)(v:Axis S 0 0 3 0 4096)(w:Axis S 0 0 24 0 8448)(a:504<=S.ℓ):Cut S 316:=by
 apply grid u v w 93 2 1 255 504 _ (by decide) a
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;have b:6*i.val+16*j.val+33*k.val=6*i'.val+16*j'.val+33*k'.val:=by lia
  have c:k.val=k'.val:=by omega
  ext<;>dsimp only<;>lia
 .decide
 .decide
lemma uBj5 (η:BF64 →+* F)(f:Frame S 512 4096 (linear η high7) (linear η low7) p)(e:S.e.natDegree=0)(dp:p.natDegree=3):Cut S 316:=by
 have d:S.U.natDegree=1536:=by have t:=f.top;omega
 have dy:S.J.natDegree=4096:=by rw[f.jd,e,zero_add]
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=3) (by omega)
 have g:Packed S 0 0 3 S.U:=(plain pu e f.en).raise (by decide)
 have m:=plain pack e f.en;have lo:(linear η low7).natDegree<=256:=ujC η _ 8 (by decide)
 have n:∀ j,1024<j->S.U.coeff j≠0->j=1536:=by
  intro j hj ne;have b:=le_natDegree_of_ne_zero ne;have:=ubit f e (i:=9) (by decide) (by omega) ne
  omega
 have o:∀ j,2048<j->S.J.coeff j≠0->j=4096:=by
  intro j hj ne;have b:=le_natDegree_of_ne_zero ne;have h:=jbit f e (ueW η high7) (by omega) ne
  have:=powerWindow j (by omega) (by omega) h
  omega
 have y:S.J.coeff 256≠0:=by
  apply jhit f e (by omega)
  rw[show (256:ℕ)=2^8 by decide,uek]
  exact (map_ne_zero η).mpr (by decide +kernel)
 have hit:(S.J^3).coeff 8448≠0:=by
  rw[cube70 S.J dy o _ (by decide)]
  exact mul_ne_zero (powHit S.J 4096 1 (topHit dy (by decide))) y
 have w:∀ j,8448<j->(S.J^3).coeff j≠0->j=12288\/j=10240\/j=9216\/j=8704\/False:=by
  intro j hj ne;rw[cube70 S.J dy o j (by omega)] at ne
  have r:=right_ne_zero_of_mul ne;have b:=le_natDegree_of_ne_zero r;have h:=jbit f e (ueW η high7) (by omega) r
  by_cases h2:512<j-8192
  .have:=powerWindow _ (by omega) h2 h
   omega
  by_cases h3:j-8192=512
  .omega
  exact False.elim (power_gap 8 _ (by omega) (by omega) h)
 have l:(S.U^2).natDegree=3072:=by rw[natDegree_pow,d]
 have a:(S.U^4).natDegree=6144:=by rw[natDegree_pow,d]
 have q:(S.U^3).natDegree=4608:=by rw[natDegree_pow,d]
 have s:∀ j,2048<j->(S.U^2).coeff j≠0->j=3072:=by
  intro j hj ne;obtain ⟨k,hk,nk⟩:=uiL S.U 1 j ne;have:=n k (by omega) nk
  omega
 have v:∀ j,4096<j->(S.U^4).coeff j≠0->j=6144:=by
  intro j hj ne;obtain ⟨k,hk,nk⟩:=uiL S.U 2 j ne;have:=n k (by omega) nk
  omega
 have z:∀ j,4096<j->(S.U^3).coeff j≠0->j=4608:=by
  intro j hj ne;rw[pow_succ] at ne;exact prod70 l d s n (by omega) (by omega) ne
 obtain ⟨v1,p1,h1,t1⟩:=peel70 ((m.pow 3).raise (by decide)) (g.pow 8)
    (by rw[natDegree_pow,d]) (by decide) w (by
     intro j hj ne;obtain ⟨k,hk,nk⟩:=uiL S.U 3 j ne;have:=n k (by omega) nk
     omega) hit
 obtain ⟨v2,p2,h2,t2⟩:=peel70 p1 ((m.mul (g.pow 4)).raise (by decide))
    (by rw[natDegree_mul (by intro h;rw[h,natDegree_zero] at dy;omega)
      (by intro h;rw[h,natDegree_zero] at a;omega),dy,a]) (by decide) t1
    (by intro j hj ne;exact prod70 dy a o v (by omega) (by omega) ne) h1
 obtain ⟨v3,p3,h3,t3⟩:=peel70 p2 (((g.pow 4).mul (g.pow 2)).raise (by decide))
    (by rw[natDegree_mul (by intro h;rw[h,natDegree_zero] at a;omega)
      (by intro h;rw[h,natDegree_zero] at l;omega),a,l]) (by decide) t2
    (by intro j hj ne;exact prod70 a l v s (by omega) (by omega) ne) h2
 obtain ⟨v4,p4,h4,t4⟩:=peel70 p3 ((m.mul (g.pow 3)).raise (by decide))
    (by rw[natDegree_mul (by intro h;rw[h,natDegree_zero] at dy;omega)
      (by intro h;rw[h,natDegree_zero] at q;omega),dy,q]) (by decide) t3
    (by intro j hj ne;exact prod70 dy q o z (by omega) (by omega) ne) h3
 have x:v4.natDegree=8448:=by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero h4);intro j hj
  by_contra nz
  exact t4 j hj nz
 obtain ⟨_,u70⟩:=f.axes e (T:=1536) (c:=3) (by omega) (by omega)
 exact uCM2 u70 (axis m dy (by decide)) (axis p4 x (by decide)) (by rw[f.len];decide)
private lemma peel76 {x y:F[X]} {D:ℕ} {B:ℕ->Prop}(d:Packed S 0 0 18 x)(e:Packed S 0 0 18 y)(dy:y.natDegree=D)(i:8448<D)(f:∀ j,8448<j->x.coeff j≠0->j=D\/B j)(c:∀ j,8448<=j->y.coeff j≠0->j=D\/(8448<j/\B j))(g:x.coeff 8448≠0):
 ∃ v:F[X],Packed S 0 0 18 v /\ v.coeff 8448≠0 /\ ∀ j,8448<j->v.coeff j≠0->B j:=by
 obtain ⟨z,cancel⟩:=trim (topHit dy (by omega)) x
 refine ⟨x+C z*y,d.add (e.scale z),?_,?_⟩
 .have a:y.coeff 8448=0:=by by_contra n;have:=c 8448 (by decide) n;omega
  rwa[coeff_add,coeff_C_mul,a,mul_zero,add_zero]
 intro j ho nz;have b:j≠D:=by intro h;subst j;exact nz cancel
 by_cases a:y.coeff j=0
 .rw[coeff_add,coeff_C_mul,a,mul_zero,add_zero] at nz
  exact (f j ho nz).resolve_left b
 exact ((c j ho.le a).resolve_left b).2
lemma uBj6 (η:BF64 →+* F)(f:Frame S 512 4096 (linear η high7) (linear η low7) p)(e:S.e.natDegree=0)(dp:p.natDegree=6):Cut S 570:=by
 have m:S.U.natDegree=3072:=by have t:=f.top;omega
 have dy:S.J.natDegree=4096:=by rw[f.jd,e,zero_add]
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=6) (by omega)
 have r:Packed S 0 0 6 S.U:=(plain pu e f.en).raise (by decide)
 have g:=plain pack e f.en;have lo:(linear η low7).natDegree<=256:=ujC η _ 8 (by decide)
 have sx:∀ j,2560<j->S.U.coeff j≠0->j=3072:=by
  intro j hj ne;have b:=le_natDegree_of_ne_zero ne;have:=ubit f e (i:=9) (by decide) (by omega) ne
  omega
 have n:∀ j,2048<j->S.J.coeff j≠0->j=4096:=by
  intro j hj ne;have b:=le_natDegree_of_ne_zero ne;have h:=jbit f e (ueW η high7) (by omega) ne
  have:=powerWindow j (by omega) (by omega) h
  omega
 have hy:S.J.coeff 256≠0:=by
  apply jhit f e (by omega)
  rw[show (256:ℕ)=2^8 by decide,uek]
  exact (map_ne_zero η).mpr (by decide +kernel)
 have hit:(S.J^3).coeff 8448≠0:=by
  rw[cube70 S.J dy n _ (by decide)]
  exact mul_ne_zero (powHit S.J 4096 1 (topHit dy (by decide))) hy
 have v:∀ j,8448<j->(S.J^3).coeff j≠0->j=12288\/j=10240\/j=9216\/j=8704\/False:=by
  intro j hj ne;rw[cube70 S.J dy n j (by omega)] at ne
  have q:=right_ne_zero_of_mul ne;have b:=le_natDegree_of_ne_zero q;have h:=jbit f e (ueW η high7) (by omega) q
  by_cases h2:512<j-8192
  .have:=powerWindow _ (by omega) h2 h
   omega
  by_cases h3:j-8192=512
  .omega
  exact False.elim (power_gap 8 _ (by omega) (by omega) h)
 have o:(S.U^2).natDegree=6144:=by rw[natDegree_pow,m]
 have y:(S.U^3).natDegree=9216:=by rw[natDegree_pow,m]
 have up:∀ j,256<j->S.U.coeff j≠0->512∣j:=by
  intro j hj ne;exact ubit f e (i:=9) (by decide) (by omega) ne
 have up2:∀ j,512<j->(S.U^2).coeff j≠0->1024∣j:=by
  intro j hj ne;obtain ⟨k,hk,nk⟩:=uiL S.U 1 j ne;have:=up k (by omega) nk
  omega
 obtain ⟨v1,p1,h1,t1⟩:=peel76 (g.pow 3) (((plain pu e f.en).pow 4).raise (by decide))
    (by rw[natDegree_pow,m]) (by decide) v (by
     intro j hj ne;obtain ⟨k,hk,nk⟩:=uiL S.U 2 j ne;have:=up k (by omega) nk
     have:=le_natDegree_of_ne_zero nk;omega) hit
 obtain ⟨v2,p2,h2,t2⟩:=peel76 p1 (g.mul (r.pow 2))
    (by rw[natDegree_mul (by intro h;rw[h,natDegree_zero] at dy;omega)
      (by intro h;rw[h,natDegree_zero] at o;omega),dy,o]) (by decide) t1
    (by
     intro j hj ne
     by_contra bad
     apply ne;rw[coeff_mul];apply Finset.sum_eq_zero;rintro ⟨k,l⟩ mem;have eq:k+l=j:=Finset.mem_antidiagonal.mp mem;change S.J.coeff k*(S.U^2).coeff l=0
     by_contra hn
     have a:=left_ne_zero_of_mul hn;have b:=right_ne_zero_of_mul hn;have w:=le_natDegree_of_ne_zero a;have dd:=le_natDegree_of_ne_zero b;have z:=up2 l (by omega) b
     have ht:=n k (by omega) a
     omega) h1
 obtain ⟨v3,p3,h3,t3⟩:=peel76 p2 (r.pow 3) y (by decide) t2 (by
    intro j hj ne
    by_contra bad
    apply ne;rw[pow_succ,coeff_mul];apply Finset.sum_eq_zero;rintro ⟨k,l⟩ mem;have eq:k+l=j:=Finset.mem_antidiagonal.mp mem;change (S.U^2).coeff k*S.U.coeff l=0
    by_contra hn
    have a:=left_ne_zero_of_mul hn;have b:=right_ne_zero_of_mul hn;have w:=le_natDegree_of_ne_zero a;have dd:=le_natDegree_of_ne_zero b;have z:=up l (by omega) b
    have ht:=up2 k (by omega) a
    omega) h2
 have d:v3.natDegree=8448\/v3.natDegree=8704:=by
  have le:=le_natDegree_of_ne_zero h3
  by_cases lt:8448<v3.natDegree
  .exact Or.inr ((t3 _ lt (topHit rfl (by omega))).resolve_right id)
  left;omega
 obtain ⟨_,u70⟩:=f.axes e (T:=3072) (c:=6) (by omega) (by omega)
 rcases d with d|d
 .apply grid u70 (axis g dy (by decide)) (axis p3 d (by decide)) 51 2 3 255 496 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have s:12*i.val+16*j.val+33*k.val=12*i'.val+16*j'.val+33*k'.val:=by omega
   have kk:k.val=k'.val:=by omega
   ext<;>dsimp only<;>omega
  .decide
  .decide
 .apply grid u70 (axis g dy (by decide)) (axis p3 d (by decide)) 88 2 1 504 504 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have s:6*i.val+8*j.val+17*k.val=6*i'.val+8*j'.val+17*k'.val:=by omega
   have kk:k.val=k'.val:=by omega
   ext<;>dsimp only<;>omega
  .decide
  .decide
lemma cut74 (η:BF64 →+* F)(f:Frame S 512 4096 (linear η high7) (linear η low7) p)(e:S.e.natDegree=0)(r:p.natDegree=4)(m:p.coeff 3≠0):Cut S 550:=by
 have d:S.U.natDegree=2048:=by have t:=f.top;omega
 have dy:S.J.natDegree=4096:=by rw[f.jd,e,zero_add]
 have n:(S.U^2).natDegree=4096:=by norm_num[natDegree_pow,d]
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=8) (by omega)
 have x:Packed S 0 0 4 S.U:=(plain pu e f.en).raise (by decide)
 have y:=plain pack e f.en
 have q:∀ j,2048<j->S.J.coeff j≠0->j=4096:=by
  intro j hj ne;have b:=le_natDegree_of_ne_zero ne;have h:=jbit f e (ueW η high7) (by omega) ne
  have:=powerWindow j (by omega) (by omega) h
  omega
 have lo:(linear η low7).natDegree<=256:=ujC η _ 8 (by decide)
 have o:∀ j,1536<j->S.U.coeff j≠0->j=2048:=by
  intro j hj ne;have b:=le_natDegree_of_ne_zero ne;have:=ubit f e (i:=9) (by decide) (by omega) ne
  omega
 have a:S.U.coeff 1536≠0:=uhit f e (i:=9) (by decide) (by omega) m
 have l:∀ j,2048<j->(S.U^2).coeff j≠0->j=3072\/j=4096:=by
  intro j hj ne;obtain ⟨k,hk,nk⟩:=uiL S.U 1 j ne;have b:=le_natDegree_of_ne_zero nk;have:=ubit f e (i:=9) (by decide) (by omega) nk
  omega
 have g:(S.U^2).coeff 3072≠0:=powHit S.U 1536 1 a;obtain ⟨v,dv,pv,sv⟩:=uA8f dy n (x.pow 2) y l q g;obtain ⟨_,u70⟩:=f.axes e (T:=2048) (c:=4) (by omega) (by omega)
 exact uCMv u70 (axis pv dv (by decide))
  (firstMix d dv x pv o a sv) (by rw[f.len];decide)
end u1Z
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace unL
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}(η:BF64 →+* F)
lemma relax {u v:ℕ}(h:Cut S u)(a:u<=v):Cut S v:=by
 obtain ⟨r,pos,g,gn,d,w⟩:=h;exact ⟨r,pos,g,gn,d.trans_le (Nat.mul_le_mul_right _ (Nat.add_le_add_right a 1)),w⟩
private lemma uAHw (y:ℕ)(f:2816<=y)(dy:256∣y)(a:y≠4096)(b:y≠8192) :
  Function.Injective (fun z:Fin (1+1) × Fin (16+1) × Fin (0+1) × Fin (255+1) =>
   z.1.val*8192+z.2.1.val*y+z.2.2.1.val*0+z.2.2.2.val):=by
 have c (i j i' j' x x':ℕ) (li:i<=1) (lxx:x<=255) (lx:x'<=255)
   (h:i*8192+j*y+x=i'*8192+j'*y+x') (li':i'<=1):j<=j':=by
  by_contra! ne
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le ne.le;rw[hv,add_mul] at h
  have g:v<=2:=by
   by_contra! bad
   have bound:3*2816<=v*y:=Nat.mul_le_mul bad f;omega
  have big:1<=v:=by omega
  interval_cases v<;>omega
 rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq;simp only[Nat.mul_zero,add_zero] at eq;have e:=c _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
 have d:=c _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
 rw[le_antisymm e d] at eq;ext<;>dsimp only<;>omega
private lemma uDc2 (f:Frame S 256 8192 (linear η high6) (linear η low6) p)(e:S.e.natDegree=0)(dy:S.U.natDegree=4096):Cut S 2650:=by
 have t:=f.top;have dt:S.U.natDegree=256*S.e.natDegree+4096:=by omega
 have c:0+max 0 p.natDegree<=16:=by omega
 obtain ⟨_,v⟩:=f.axes e (T:=4096) (by omega) c
 obtain ⟨V,lo,rg,w⟩:=step6 η f e c (by omega) dt
 by_cases d:V<256
 .apply grid v w (flat S) 1 1 0 31 2 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have b:j.val=0\/j.val=1:=by omega
   have a:j'.val=0\/j'.val=1:=by omega
   rcases b with b|b<;>rcases a with a|a <;>
    simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
  .omega
  .decide
 apply grid v w (flat S) 6 1 0 255 13 _ (by decide) (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;have b:j.val=0\/j.val=1:=by omega
  have a:j'.val=0\/j'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a <;>
   simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
private lemma uDc3 (f:Frame S 256 8192 (linear η high6) (linear η low6) p)(e:S.e.natDegree=0)(dy:S.U.natDegree=8192):Cut S 5200:=by
 have t:=f.top;have dt:S.U.natDegree=256*S.e.natDegree+8192:=by omega
 have c:0+max 0 p.natDegree<=32:=by omega
 obtain ⟨_,v⟩:=f.axes e (T:=8192) (by omega) c
 obtain ⟨V,lo,rg,w⟩:=uBOU η f e c (by omega) dt
 by_cases d:V<256
 .apply grid v w (flat S) 1 1 0 63 2 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have b:j.val=0\/j.val=1:=by omega
   have a:j'.val=0\/j'.val=1:=by omega
   rcases b with b|b<;>rcases a with a|a <;>
    simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
  .omega
  .decide
 apply grid v w (flat S) 6 1 0 255 12 _ (by decide) (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;have b:j.val=0\/j.val=1:=by omega
  have a:j'.val=0\/j'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a <;>
   simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
lemma uAea (f:Frame S 256 8192 (linear η high6) (linear η low6) p)(d:2688<=S.U.natDegree)(c:S.U.natDegree<=3072):
  Cut S (2*S.U.natDegree/3):=by
 by_cases b:0<S.e.natDegree
 .exact relax (uk4.uAZf η f b (by omega)) (by omega)
 have e:S.e.natDegree=0:=by omega
 have t:=f.top;have a:0+max 0 p.natDegree<=12:=by omega
 obtain ⟨u,v⟩:=f.axes e (T:=S.U.natDegree) (by omega) a
 apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw[f.len];decide)
 .exact uAHw _ (by omega) (by omega) (by omega) (by omega)
 .omega
 .decide
lemma uAHQ (f:Frame S 256 8192 (linear η high6) (linear η low6) p)(h:3200<=S.U.natDegree)(g:S.U.natDegree<=9344):
  Cut S ((8319+164*S.U.natDegree)/256):=by
 by_cases d:0<S.e.natDegree
 .exact uk4.uAZf η f d g
 have e:S.e.natDegree=0:=by lia
 have t:=f.top
 by_cases a:S.U.natDegree=4096
 .exact relax (uDc2 η f e a) (by omega)
 by_cases b:S.U.natDegree=8192
 .exact relax (uDc3 η f e b) (by omega)
 have c:0+max 0 p.natDegree<=37:=by lia
 obtain ⟨u,v⟩:=f.axes e (T:=S.U.natDegree) (by omega) c
 apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw[f.len];decide)
 .exact uAHw _ (by omega) (by omega) a b
 .lia
 .decide
lemma uBCC (f:Frame S 256 8192 (linear η high6) (linear η low6) p)(d:9472<=S.U.natDegree)(c:S.U.natDegree<=10880):
  Cut S ((8319+S.U.natDegree)/3):=by
 by_cases b:0<S.e.natDegree
 .simpa using uk4.uBT6 η f b c
 have e:S.e.natDegree=0:=by omega
 have t:=f.top;have a:0+max 0 p.natDegree<=42:=by omega
 obtain ⟨u,v⟩:=f.axes e (T:=S.U.natDegree) (by omega) a
 apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw[f.len];decide)
 .exact uAHw _ (by omega) (by omega) (by omega) (by omega)
 .omega
 .decide
private lemma uDc4 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)(e:S.e.natDegree=0)(dy:S.U.natDegree=4096):Cut S 2108:=by
 have t:=f.top;have dt:S.U.natDegree=512*S.e.natDegree+4096:=by omega
 have c:0+max 0 p.natDegree<=8:=by omega
 obtain ⟨_,v⟩:=f.axes e (T:=4096) (by omega) c
 obtain ⟨V,lo,rg,w⟩:=uBOV η f e c (by omega) dt
 by_cases d:V<256
 .apply grid v w (flat S) 1 1 0 63 3 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have b:j.val=0\/j.val=1:=by omega
   have a:j'.val=0\/j'.val=1:=by omega
   rcases b with b|b<;>rcases a with a|a <;>
    simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
  .omega
  .decide
 apply grid v w (flat S) 15 1 0 255 31 _ (by decide) (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;have b:j.val=0\/j.val=1:=by omega
  have a:j'.val=0\/j'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a <;>
   simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
lemma uC85 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)(b:S.U.natDegree<=768):Cut S 278:=by
 by_cases a:0<S.e.natDegree
 .exact relax (uk4.uARl η f a (by omega)) (by omega)
 have t:=f.top;exact relax (utN.rank72 η f (by omega) (by omega)) (by decide)
lemma uC86 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)(q:1024<=S.U.natDegree)(o:S.U.natDegree<=3840):
  Cut S ((S.U.natDegree-160)/2):=by
 by_cases g:0<S.e.natDegree
 .exact relax (uk4.uARl η f g (by omega)) (by omega)
 have e:S.e.natDegree=0:=by lia
 have t:=f.top
 by_cases b:p.natDegree<=2
 .exact relax (utN.rank72 η f e b) (by omega)
 by_cases d:p.natDegree=4
 .by_cases a:p.coeff 3=0
  .exact relax (utN.rank74 η f e d.le a) (by omega)
  exact relax (u1Z.cut74 η f e d a) (by omega)
 by_cases h:p.natDegree=3
 .obtain ⟨u,v⟩:=f.axes e (T:=1536) (c:=3) (by omega) (by omega)
  apply grid u v (flat S) 6 7 0 255 52 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases l:p.natDegree=5
 .obtain ⟨u,v⟩:=f.axes e (T:=2560) (c:=5) (by omega) (by omega)
  apply grid u v (flat S) 2 6 0 255 20 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases m:p.natDegree=6
 .obtain ⟨u,v⟩:=f.axes e (T:=3072) (c:=6) (by omega) (by omega)
  apply grid u v (flat S) 2 5 0 255 17 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases n:p.natDegree=7
 .obtain ⟨u,v⟩:=f.axes e (T:=3584) (c:=7) (by omega) (by omega)
  apply grid u v (flat S) 2 4 0 255 14 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 lia
lemma uC87 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)(n:4096<=S.U.natDegree)(m:S.U.natDegree<=6144):
  Cut S ((S.U.natDegree+120-128*S.e.natDegree)/2):=by
 have t:=f.top
 by_cases b:0<S.e.natDegree
 .exact relax (uk4.uARl η f b (by omega)) (by omega)
 have e:S.e.natDegree=0:=by lia
 by_cases a:S.U.natDegree=4096
 .exact relax (uDc4 η f e a) (by omega)
 by_cases l:p.natDegree=9
 .obtain ⟨u,v⟩:=f.axes e (T:=4608) (c:=9) (by omega) (by omega)
  apply grid u v (flat S) 2 2 0 255 8 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases d:p.natDegree=10
 .obtain ⟨u,v⟩:=f.axes e (T:=5120) (c:=10) (by omega) (by omega)
  apply grid u v (flat S) 2 2 0 255 8 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases g:p.natDegree=11
 .obtain ⟨u,v⟩:=f.axes e (T:=5632) (c:=11) (by omega) (by omega)
  apply grid u v (flat S) 2 1 0 127 5 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases h:p.natDegree=12
 .obtain ⟨u,v⟩:=f.axes e (T:=6144) (c:=12) (by omega) (by omega)
  apply grid u v (flat S) 2 2 0 255 8 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 lia
lemma uC87_4608 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)(e:S.e.natDegree=0)(a:p.natDegree=9):Cut S 642:=by
 have t:=f.top;obtain ⟨u,v⟩:=f.axes e (T:=4608) (c:=9) (by omega) (by omega)
 apply grid u v (flat S) 8 63 0 511 504 642 (by decide) (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;ext<;>dsimp only<;>omega
 .omega
 .decide
lemma uC87_5120 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)(e:S.e.natDegree=0)(a:p.natDegree=10):Cut S 1090:=by
 have t:=f.top;obtain ⟨u,v⟩:=f.axes e (T:=5120) (c:=10) (by omega) (by omega)
 apply grid u v (flat S) 4 105 0 1023 509 1090 (by decide) (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;ext<;>dsimp only<;>lia
 .lia
 .decide
lemma uC87_5632 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)(e:S.e.natDegree=0)(a:p.natDegree=11):Cut S 694:=by
 have t:=f.top;obtain ⟨u,v⟩:=f.axes e (T:=5632) (c:=11) (by omega) (by omega)
 apply grid u v (flat S) 10 55 0 511 506 694 (by decide) (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;ext<;>dsimp only<;>lia
 .lia
 .decide
lemma uC87_6144 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)(e:S.e.natDegree=0)(a:p.natDegree=12):Cut S 2080:=by
 have t:=f.top;obtain ⟨u,v⟩:=f.axes e (T:=6144) (c:=12) (by omega) (by omega)
 apply grid u v (flat S) 2 170 0 2047 507 2080 (by decide) (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;ext<;>dsimp only<;>lia
 .lia
 .decide
end unL
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJClose53
