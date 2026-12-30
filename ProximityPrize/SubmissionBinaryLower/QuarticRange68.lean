import ProximityPrize.SubmissionBinaryLower.Tower67
import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8800
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)
local notation "Low" => (linear η low5)
local notation "High" => (linear η high5)
local notation "Whole" => (linear η row21)
private lemma small (w:List BF64) {p:F[X]}(a:p.natDegree<64):
 readVec η 6 w p=0:=by
 rw[<-read_zero η 6 w];apply read_agree;intro j hj _;rw[coeff_zero];apply coeff_eq_zero_of_natDegree_lt;exact a.trans_le (show (2:ℕ)^6<=2^j from Nat.pow_le_pow_right (by decide) hj)
private lemma silent (w:List BF64)(b:w.length=8)(p:F[X])(n:ℕ)(a:14<=n):
 readVec η 6 w (p^(2^n))=0:=by
 rw[<-read_zero η 6 w];apply read_agree;intro j _ hj;rw[coeff_zero]
 exact pure_coeff p n _ (Nat.not_dvd_of_pos_of_lt (by positivity)
   (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega)))
private lemma late (w:List BF64)(b:w.length=8) {p Q:F[X]}(a:Q=Low+p^128)(n:ℕ)(c:7<=n):
 readVec η 6 w (Q^(2^n))=η (dot 6 w (shift n low5)):=by
 rw[a,add_pow_char_pow _ _ 2 n,read_add,ujc,ui0,
   <-pow_mul,show 128*2^n=2^(7+n) by rw[pow_add];rfl,silent η w b p _ (by omega),add_zero]
private lemma measure (w:List BF64)(f:w.length=8) {p Q:F[X]} {d c a:F}(b:Q=Low+p^128)(g:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512)(j:ℕ):
 readVec η 6 w (Q^(2^j))=η (dot 6 w (shift j row21))+
   (d^128)^(2^j)*η (dot 6 w (shift (7+j) low5))+
   (c^128)^(2^j)*η (dot 6 w (shift (8+j) low5))+
   (a^128)^(2^j)*η (dot 6 w (shift (9+j) low5)):=by
 have e:=congrArg (fun x:F[X]=>readVec η 6 w (x^(2^j))) g
 rw[e];simp only[add_pow_char_pow _ _ 2 j,mul_pow,<-map_pow,read_add,read_scale]
 rw[ujc,ui0,<-pow_mul Q 128 (2^j),<-pow_mul Q 256 (2^j),<-pow_mul Q 512 (2^j),
   show 128*2^j=2^(7+j) by rw[pow_add];rfl,
   show 256*2^j=2^(8+j) by rw[pow_add];rfl,
   show 512*2^j=2^(9+j) by rw[pow_add];rfl,
   late η w f b _ (by omega),late η w f b _ (by omega),late η w f b _ (by omega)]
private def uAh9:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b]
private lemma uCbC : ucw.sq low5=uAh9:=by decide +kernel
private lemma uBc7 : shift 1 low5=uAh9:=by rw[shift,shift,uCbC]
private def uAiB:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8]
private lemma uCbF : ucw.sq uAh9=uAiB:=by decide +kernel
private lemma uBc8 : shift 2 low5=uAiB:=by rw[shift,uBc7,uCbF]
private def uAiC:List BF64:=[0,0,0,elt 0x7045e02d52c63e32,elt 0x44d2c68f5e9b65d7,elt 0x7ade73b94b028751,elt 0xa9e633665d70adc3,elt 0x17fe07b595b3eadd,elt 0x3ea038e1788dd020,elt 0xb7bfb44bfac95eaa]
private lemma uCbG : ucw.sq uAiB=uAiC:=by decide +kernel
private lemma uBc9 : shift 3 low5=uAiC:=by rw[shift,uBc8,uCbG]
private def uAiD:List BF64:=[0,0,0,0,elt 0xd605e1b819546e74,elt 0xa0e32a2e65cb9609,elt 0xd1ee6c198764a0c1,elt 0xbb8d08dc33278d83,elt 0x5bd145195585e7fa,elt 0x655aec5120c7181b,elt 0xe385e040a7e5f2a9]
private lemma uCbH : ucw.sq uAiC=uAiD:=by decide +kernel
private lemma uBdA : shift 4 low5=uAiD:=by rw[shift,uBc9,uCbH]
private def uAiE:List BF64:=[0,0,0,0,0,elt 0x6b9d10bc0849a491,elt 0xb8164c322bb86b07,elt 0x2b090f0d9f704d9b,elt 0xb4b4c37e46962c2f,elt 0xbca12b0be5be4884,elt 0xd9aafdbe1a31aa45,elt 0x586495bd4905f400]
private lemma uCbI : ucw.sq uAiD=uAiE:=by decide +kernel
private lemma uBdB : shift 5 low5=uAiE:=by rw[shift,uBdA,uCbI]
private def uAiF:List BF64:=[0,0,0,0,0,0,elt 0xdaf1cc2a5f16f16a,elt 0xb5855f9da3357723,elt 0x2be213db1756462e,elt 0xa6a2f7a37426c413,elt 0xe467e94f7af746fd,elt 0x6c99afaa4429a04c,elt 0xbd80dda78fbdb070]
private lemma uCbJ : ucw.sq uAiE=uAiF:=by decide +kernel
private lemma uBdC : shift 6 low5=uAiF:=by rw[shift,uBdB,uCbJ]
private def uAiG:List BF64:=[0,0,0,0,0,0,0,elt 0x7cfe060822717ea9,elt 0xf2a8c4bbb914d834,elt 0x6ba50d780b6469e3,elt 0xb8caa87f56d1ad28,elt 0x8f588d50acee217,elt 0xcb66d99cef01bae7,elt 0xf0388556296db89d]
private lemma uCbK : ucw.sq uAiF=uAiG:=by decide +kernel
private lemma uAaf : shift 7 low5=uAiG:=by rw[shift,uBdC,uCbK]
private def uAiH:List BF64:=[0,0,0,0,0,0,0,0,elt 0xc473151d1488429a,elt 0x422babd720f6b4e6,elt 0xdaf4b9bb132b95de,elt 0xa0d327abee90c41d,elt 0x68356f992c36bbe,elt 0x22e3ddda28998824,elt 0x341659784eaebcc]
private lemma uCbL : ucw.sq uAiG=uAiH:=by decide +kernel
private lemma uAag : shift 8 low5=uAiH:=by rw[shift,uAaf,uCbL]
private def uAiI:List BF64:=[0,0,0,0,0,0,0,0,0,elt 0x70a187370aaf5d6e,elt 0xb46c3fa5efa03ec8,elt 0x6cae02f3f0cce0a2,elt 0xf8532a773dd1abbc,elt 0x40de9073be9e448f,elt 0x682b5d312c2c69bc,elt 0x4066e45e89e88a97]
private lemma uCbM : ucw.sq uAiH=uAiI:=by decide +kernel
private lemma uAah : shift 9 low5=uAiI:=by rw[shift,uAag,uCbM]
private def uAiA:List BF64:=[0,0,0,0,0,0,0,0,0,0,elt 0xc742e848d0966288,elt 0xe2e49f707555fdb1,elt 0x8e76fb4c546b4368,elt 0x490fa762ee883d6,elt 0xf5532d4ecb118739,elt 0xde906ee6b82a3250,elt 0xf040899b5df5ed12]
private lemma uCbD : ucw.sq uAiI=uAiA:=by decide +kernel
private lemma uAae : shift 10 low5=uAiA:=by rw[shift,uAah,uCbD]
private def uA8V:List BF64:=[0,0,0,0,0,0,0,0,0,0,0,elt 0x20c6f17f0ec5f6c1,elt 0x97a0ca789578240,elt 0xd60dd29e11b3a36a,elt 0x5e28f4741a897c8,elt 0x56efaa762b7fb21c,elt 0x295adf45de1f0c9d,elt 0x1650e517928cdcf2]
private lemma uCbE : ucw.sq uAiA=uA8V:=by decide +kernel
private lemma uArj : shift 11 low5=uA8V:=by rw[shift,uAae,uCbE]
private def uAlT:List BF64:=[0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e,elt 0x59bb4300a09c0d78,elt 0x29e16aec2fa0da26,elt 0xafc73effc9e76542,elt 0x4ba08747f0f595,elt 0x63ae1c1e35140f18,elt 0xc1d3423d1f23265b,elt 0x5d3ff7dcab1b4de7,elt 0x92b79ef5f043de09,elt 0x68263589e43c14d6,elt 0xe932096cf045c19,elt 0xd585f05b3857c37b,elt 0x56720eb4f90f0394,elt 0xeb246e9aa1ec67d1,elt 1]
private lemma uCbN : ucw.sq row21=uAlT:=by decide +kernel
private lemma uAai : shift 1 row21=uAlT:=by rw[shift,shift,uCbN]
private def uBFE:List BF64:=[0,0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f,elt 0xe9ddf0e6b026155b,elt 0x6e89581a8bef1f64,elt 0xfb4125d2640a1059,elt 0x1014e3b1f91780d6,elt 0xd960aa0c1c251d47,elt 0x71496f73b478616f,elt 0xe82e71451691387e,elt 0x8e6aa6c48d4f06b0,elt 0x8ed0688c77bd97d4,elt 0x574fdb677d56db9d,elt 0x6fedd0b95704b8b3,elt 0xff9cc739071ff7bb,elt 0x5eb639e1cf0f8cec,elt 1]
private lemma uCbO : ucw.sq uAlT=uBFE:=by decide +kernel
private lemma uArk : shift 2 row21=uBFE:=by rw[shift,uAai,uCbO]
private def read0:List BF64:=[elt 0x61378ac051284f9,elt 0x8c9bbeda709d1bcd,elt 0x68e4389e394602b5,elt 0xdfe49721119c4a96,elt 0x12e42557d094bebf,elt 0xf0089a58aa933d81,elt 0xb735353cc95bd2a0,elt 0x1c5b2710f472410b]
private lemma uDGF : dot 6 read0 high5=elt 0xf56f1c29346e9a95:=by decide +kernel
private lemma uDGG : dot 6 read0 (shift 0 row21)=1:=by decide +kernel
private lemma uDGJ : dot 6 read0 (shift 1 row21)=0:=by rw[uAai];decide +kernel
private lemma uDGK : dot 6 read0 (shift 2 row21)=0:=by rw[uArk];decide +kernel
private lemma uDGL : dot 6 read0 (shift 7 low5)=0:=by rw[uAaf];decide +kernel
private lemma uDGM : dot 6 read0 (shift 8 low5)=0:=by rw[uAag];decide +kernel
private lemma uDGN : dot 6 read0 (shift 9 low5)=0:=by rw[uAah];decide +kernel
private lemma uDGH : dot 6 read0 (shift 10 low5)=0:=by rw[uAae];decide +kernel
private lemma uDGI : dot 6 read0 (shift 11 low5)=0:=by rw[uArj];decide +kernel
private lemma uCb8 {p Q:F[X]} {d c a:F}(g:p.natDegree<64)(e:Q=Low+p^128)(b:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512)(f:p=High+C d*Q+C c*Q^2+C a*Q^4):
 d=η (elt 0xf56f1c29346e9a95):=by
 have h:=congrArg (readVec η 6 read0) f;have h0:=measure η read0 (by decide) e b 0
 have h1:=measure η read0 (by decide) e b 1
 have h2:=measure η read0 (by decide) e b 2
 rw[small η read0 g,read_add,read_add,read_add,ui0,read_scale,
  read_scale,read_scale,uDGF] at h
 simp only[Nat.reduceAdd,uDGG,uDGJ,uDGK,
   uDGL,uDGM,uDGN,uDGH,uDGI,
   map_zero,map_one,mul_zero,zero_add,add_zero,mul_one,pow_zero,pow_one] at h0 h1 h2
 change readVec η 6 read0 (Q^2)=0 at h1;change readVec η 6 read0 (Q^4)=0 at h2;rw[h0,h1,h2] at h;simp only[mul_zero,add_zero,mul_one,add_zero] at h;exact (eq_neg_of_add_eq_zero_right h.symm).trans (CharTwo.neg_eq _)
private def read3:List BF64:=[elt 0xcb478ec32e88c3d9,elt 0xbd41e815c8522350,elt 0x4f6df88686fcedca,elt 0x2d91d7807d5429f,elt 0xe1af82f2a6c3774d,elt 0x2d27ac79b1a5e3bc,elt 0xdded8c99adab3832,elt 0x8d199fba6991ac39]
private lemma uDGO : dot 6 read3 high5=elt 0xdca0fc62a69ab1c9:=by decide +kernel
private lemma uDGP : dot 6 read3 (shift 0 row21)=0:=by decide +kernel
private lemma uDGS : dot 6 read3 (shift 1 row21)=0:=by rw[uAai];decide +kernel
private lemma uDGT : dot 6 read3 (shift 2 row21)=0:=by rw[uArk];decide +kernel
private lemma uDGU : dot 6 read3 (shift 7 low5)=1:=by rw[uAaf];decide +kernel
private lemma uDGV : dot 6 read3 (shift 8 low5)=0:=by rw[uAag];decide +kernel
private lemma uDGW : dot 6 read3 (shift 9 low5)=0:=by rw[uAah];decide +kernel
private lemma uDGQ : dot 6 read3 (shift 10 low5)=0:=by rw[uAae];decide +kernel
private lemma uDGR : dot 6 read3 (shift 11 low5)=0:=by rw[uArj];decide +kernel
private lemma uCb9 {p Q:F[X]} {d c a:F}(g:p.natDegree<64)(e:Q=Low+p^128)(b:Q=Whole+C (d^128)*Q^128+C (c^128)*Q^256+C (a^128)*Q^512)(f:p=High+C d*Q+C c*Q^2+C a*Q^4):
 d*d^128=η (elt 0xdca0fc62a69ab1c9):=by
 have h:=congrArg (readVec η 6 read3) f;have h0:=measure η read3 (by decide) e b 0
 have h1:=measure η read3 (by decide) e b 1
 have h2:=measure η read3 (by decide) e b 2
 rw[small η read3 g,read_add,read_add,read_add,ui0,read_scale,
  read_scale,read_scale,uDGO] at h
 simp only[Nat.reduceAdd,uDGP,uDGS,uDGT,
   uDGU,uDGV,uDGW,uDGQ,uDGR,
   map_zero,map_one,mul_zero,zero_add,add_zero,mul_one,pow_zero,pow_one] at h0 h1 h2
 change readVec η 6 read3 (Q^2)=0 at h1;change readVec η 6 read3 (Q^4)=0 at h2;rw[h0,h1,h2] at h;simp only[mul_zero,add_zero,mul_one,add_zero] at h;exact (eq_neg_of_add_eq_zero_right h.symm).trans (CharTwo.neg_eq _)
private lemma dd68 : elt 0xf56f1c29346e9a95^128=elt 0xac0eed3ac36cdd8e:=by
 have a:elt 0xf56f1c29346e9a95^2=elt 0x3bacf535d342b8b:=by decide +kernel
 rw[show (128:ℕ)=2*64 by decide,pow_mul,a]
 have b:elt 0x3bacf535d342b8b^2=elt 0x1120b4bb7343eb32:=by decide +kernel
 rw[show (64:ℕ)=2*32 by decide,pow_mul,b]
 have c:elt 0x1120b4bb7343eb32^2=elt 0xe1e7c03e2f3b4b3:=by decide +kernel
 rw[show (32:ℕ)=2*16 by decide,pow_mul,c]
 have d:elt 0xe1e7c03e2f3b4b3^2=elt 0x5318491885604572:=by decide +kernel
 rw[show (16:ℕ)=2*8 by decide,pow_mul,d]
 have e:elt 0x5318491885604572^2=elt 0xeb6609c1a6ca08df:=by decide +kernel
 rw[show (8:ℕ)=2*4 by decide,pow_mul,e]
 have f:elt 0xeb6609c1a6ca08df^2=elt 0x5ea28d98069c210f:=by decide +kernel
 rw[show (4:ℕ)=2*2 by decide,pow_mul,f]
 have g:elt 0x5ea28d98069c210f^2=elt 0xac0eed3ac36cdd8e:=by decide +kernel
 exact g
private lemma uCBv (L H q:F[X])(d c a:F):
 L+(H+C d*q+C c*q^2+C a*q^4)^(2^7)=
   L+H^128+C (d^128)*q^128+C (c^128)*q^256+C (a^128)*q^512:=by
 rw[add_pow_char_pow _ _ 2 7,add_pow_char_pow _ _ 2 7,add_pow_char_pow _ _ 2 7];rw[mul_pow,mul_pow,mul_pow,<-map_pow,<-map_pow,<-map_pow,<-pow_mul q 2,<-pow_mul q 4];simp only[<-add_assoc]
 <;> rfl
private lemma uDHE {L H W p q:F[X]} {d c a:F}(f:q=L+p^128)(b:p=H+C d*q+C c*q^2+C a*q^4)(e:W=L+H^128):
 q=W+C (d^128)*q^128+C (c^128)*q^256+C (a^128)*q^512:=by
 rw[e];exact f.trans ((congrArg (fun u:F[X]=>L+u^128) b).trans (uCBv L H q d c a))
lemma avoidAdditive {p Q:F[X]} {d c a:F}(h:p.natDegree<64)(e:Q=Low+p^128)(b:p=High+C d*Q+C c*Q^2+C a*Q^4):False:=by
 have i:Whole=Low+High^128:=by
  have j:row21=plus low5 (shift 7 high5):=by decide +kernel
  rw[show (128:ℕ)=2^7 by decide,ujc,j]
  unfold linear;rw[lplus]
 have f:=uDHE e b i;have g:=uCb8 η h e f b;have o:=uCb9 η h e f b;rw[g,<-map_pow,<-map_mul] at o;rw[dd68] at o
 exact (by decide +kernel : elt 0xf56f1c29346e9a95*elt 0xac0eed3ac36cdd8e≠elt 0xdca0fc62a69ab1c9)
   (η.injective o)
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial ucw R67 ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def rowW:List BF64:=[elt 0x2ff9657b4979dbec,elt 0x1540e94b0c82d80a,elt 0x8e318052b7051268,elt 0x14f8b53b5790d0eb]
def rowT:List BF64:=[elt 0xd739d42182f09bf7,elt 0xddc17317925b9031,elt 0x9c7537967fa6c76]
private lemma splitW : ucw.sq rowV=plus (plus rowW
 (ucw.scale (elt 0xafda8de7a91fc8b1) rowU))
 (ucw.scale (elt 0xd2004aa7ddbdf4eb) rowV):=by decide +kernel
private lemma splitT : rowZ=plus rowT (ucw.scale (elt 0xc39bd0bd0028e8f3) rowW):=by decide +kernel
structure Tail {l y:F[X]}(s:Basis l y) where
 w:F[X]
 t:F[X]
 a:F
 b:F
 c:F
 dw : w.natDegree=8
 dt : t.natDegree=4
 mid : s.v^2=w+C a*s.u+C b*s.v
 top : s.z=t+C c*w
def tail (η:BF64 →+* F):Tail (basis η) where
 w:=linear η rowW
 t:=linear η rowT
 a:=η (elt 0xafda8de7a91fc8b1)
 b:=η (elt 0xd2004aa7ddbdf4eb)
 c:=η (elt 0xc39bd0bd0028e8f3)
 dw:=udv η rowW 3 (by decide) (by decide +kernel)
 dt:=udv η rowT 2 (by decide) (by decide +kernel)
 mid:=by
  change (linear η rowV)^2=_;unfold linear;rw[<-lsq,splitW,lplus,lplus,lscale,lscale]
  rfl
 top:=by
  change linear η rowZ=_;unfold linear;rw[splitT,lplus,lscale]
  rfl
def fourth (a b c d e x z:F[X]):F[X]:=
 a*x^4+b*x^3*z+c*x^2*z^2+d*x*z^3+e*z^4
variable {l y:F[X]}(s:Basis l y)
def Small (n:F[X]):Prop:=∃a b:F[X],L2 s a /\ Flat b /\ n=a+b*s.v
lemma small3 {n:F[X]}(c:Small s n):L3 s n:=by
 obtain ⟨a,b,ha,hb,rfl⟩:=c;exact ⟨a,b,ha,(close1 l).lift (flatClosed.lift hb l) s.u,rfl⟩
variable [PerfectRing F 2]
lemma lfour : l^4=s.v+C s.b*l+C s.c*s.u+(C s.a)^2*l^2+(s.q^128)^2:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,s.low,
  add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,s.mid,s.low]
 <;> ring
lemma fourthSmall {a b c d e:F[X]}(f:Flat a)(h:Flat b)(i:Flat c)(j:Flat d)(m:Flat e):
 Small s (fourth a b c d e l 1):=by
 have h1:=close1 l;have h2:=close2 s;have p:L2 s (a*l):=firstL s (flatClosed.lift f l);have q:L2 s (a*s.u):=h1.times (flatClosed.lift f l) s.u;have r:L2 s (a*l^2):=firstSquare s (flatClosed.lift f l)
 have k:L2 s (a*(s.q^128)^2):=h1.lift
  (flatClosed.lift (flatClosed.sc f ⟨s.q^2,by rw[<-pow_mul,<-pow_mul]⟩) l) s.u
 have g:=h2.add (h2.add (h2.add (h2.add (h2.scale p s.b) (h2.scale q s.c))
  (h2.scale r (s.a^2))) k) (cubeLayer s h i j m)
 refine ⟨_,a,g,f,?_⟩;unfold fourth cube;rw[lfour s,map_pow];ring
variable (r:Tail s)
abbrev L4 {l y:F[X]} {s:Basis l y}(r:Tail s):F[X]->Prop:=Layer (L3 s) r.w
lemma close4:Closed (L4 r):=(close3 s).layer r.w
lemma uBN4:Spaced (L4 r) 8:=Spaced.down (d:=8) (by decide) (uAXO s) r.w r.dw
lemma thirdL {n:F[X]}(c:Small s n):L3 s (n*l):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=c;rw[add_mul,mul_right_comm b s.v l]
 exact (close3 s).add (secondL s ha) ((close2 s).times
   ((close1 l).lift (flatClosed.times hb l) s.u) s.v)
lemma thirdU {n:F[X]}(c:Small s n):L3 s (n*s.u):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=c;rw[add_mul,mul_right_comm b s.v s.u]
 exact (close3 s).add (secondU s ha) ((close2 s).times
   ((close1 l).times (flatClosed.lift hb l) s.u) s.v)
lemma thirdV {n:F[X]}(d:Small s n):L4 r (n*s.v):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=d;have h2:=close2 s;have h3:=close3 s;have h4:=close4 s r;have c:L2 s b:=(close1 l).lift (flatClosed.lift hb l) s.u;rw[add_mul,mul_assoc,<-_root_.sq,r.mid,mul_add,mul_add,mul_left_comm b (C r.a),mul_left_comm b (C r.b)]
 exact h4.add (h3.lift (h2.times ha s.v) r.w)
  (h4.add (h4.add (h3.times (h2.lift c s.v) r.w)
   (h3.lift (h3.scale (secondU s c) r.a) r.w))
   (h3.lift (h3.scale (h2.times c s.v) r.b) r.w))
lemma uDLN {n u:F[X]}(a:Small s n)(f:Small s u):
 ∃b:F[X],L4 r b /\ y*n+u=r.t*n+b:=by
 have h3:=close3 s;have h4:=close4 s r
 refine ⟨_,h4.add (h4.add (h4.add (h4.add
  (h3.lift (h3.scale (thirdL s a) s.d) r.w)
  (h3.lift (h3.scale (thirdU s a) s.e) r.w))
  (h4.scale (thirdV s r a) s.g))
  (h4.scale (h3.times (small3 s a) r.w) r.c))
  (h3.lift (small3 s f) r.w),?_⟩
 linear_combination n*s.top+n*r.top
include r in
lemma jump4 {n u p e:F[X]}(f:Small s n)(k:Small s u)(g:n≠0)(d:e≠0)(a:p*n=e*(y*n+u)):
 ∃i:ℕ,p.natDegree=e.natDegree+4*i /\ 0 < i:=by
 obtain ⟨b,hb,ee⟩:=uDLN s r f k;have o:r.t≠0:=by intro z;have:=r.dt;rw[z,natDegree_zero] at this;omega
 have dt:(r.t*n).natDegree=4+n.natDegree:=by rw[natDegree_mul o g,r.dt]
 have q:16∣n.natDegree:=uAXO s (small3 s f);have db:8∣b.natDegree:=uBN4 s r hb;have l:(r.t*n).natDegree≠b.natDegree:=by omega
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial ucw R67 ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {l y:F[X]}
private lemma block {a b:F[X]}(f:Flat a)(db:b.natDegree<128)
 {m i:ℕ}(k:128∣m)(h:i<128):
 (a*b).coeff (m+i)=a.coeff m*b.coeff i:=by
 rw[coeff_mul,Finset.sum_eq_single (m,i)]
 .rintro ⟨u,v⟩ mem ne
  have eq:u+v=m+i:=Finset.mem_antidiagonal.mp mem;change a.coeff u*b.coeff v=0
  by_cases c:a.coeff u=0
  .rw[c,zero_mul]
  by_cases d:b.coeff v=0
  .rw[d,mul_zero]
  have g:=le_natDegree_of_ne_zero d;obtain ⟨q,rfl⟩:=f;obtain ⟨j,hj,_⟩:=uiL q 7 u c;norm_num at hj;apply False.elim;apply ne;exact Prod.ext (by dsimp;omega) (by dsimp;omega)
 .intro e
  exact False.elim (e (Finset.mem_antidiagonal.mpr rfl))
private lemma slice {N x a b c d e r s t u v:F[X]}(k:Flat N)(l:Flat a)(n:Flat b)(o:Flat c)(p:Flat d)(q:Flat e)(hx:x.natDegree<128)(w:r.natDegree<128)(y:s.natDegree<128)(ht:t.natDegree<128)(hu:u.natDegree<128)(hv:v.natDegree<128)(j:N*x=a*r+b*s+c*t+d*u+e*v) {m:ℕ}(g:128∣m):
 C (N.coeff m)*x=C (a.coeff m)*r+C (b.coeff m)*s+C (c.coeff m)*t+
   C (d.coeff m)*u+C (e.coeff m)*v:=by
 ext i;simp only[coeff_add,coeff_C_mul]
 by_cases f:i<128
 .have h:=congrArg (fun z:F[X]=>z.coeff (m+i)) j
  rw[block k hx g f,coeff_add,coeff_add,coeff_add,coeff_add,
    block l w g f,block n y g f,block o ht g f,block p hu g f,block q hv g f] at h
  exact h
 rw[coeff_eq_zero_of_natDegree_lt (by omega:x.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:r.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:s.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:t.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:u.natDegree < i),
  coeff_eq_zero_of_natDegree_lt (by omega:v.natDegree < i)]
 ring
def linearPart (s:Basis l y)(a b c d e:F[X]) :=
 a*s.v+b*(l*s.u)+c*s.u+d*l+e
variable (s:Basis l y)
lemma constantRows {N a b c d g p e:F[X]}(i:Flat N)(r:Flat a)(t:Flat b)(w:Flat c)(x:Flat d)(fg:Flat g)(nn:N≠0)(dy:y.natDegree=64)(pd:p.natDegree<=33)(ed:e.natDegree<=1)(h:p*N=e*(y*N+linearPart s a b c d g)):
 ∃A B D E G:F,p=e*(y+linearPart s (C A) (C B) (C D) (C E) (C G)):=by
 have dl:=s.dl;have du:=s.du;have dv:=s.dv
 have hh:N*(p-e*y)=a*(e*s.v)+b*(e*(l*s.u))+c*(e*s.u)+d*(e*l)+g*e:=by
  unfold linearPart at h;linear_combination h
 have dg:(l*s.u).natDegree<=96:=natDegree_mul_le.trans (by omega)
 have de:(e*y).natDegree<=65:=natDegree_mul_le.trans (by omega)
 have q:(p-e*y).natDegree<128:=(natDegree_sub_le p (e*y)).trans_lt (by omega)
 have j:(e*s.v).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 have k:(e*(l*s.u)).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 have n:(e*s.u).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 have o:(e*l).natDegree<128:=natDegree_mul_le.trans_lt (by omega)
 let m:=N.natDegree;let z:=N.coeff m;have zn:z≠0:=leadingCoeff_ne_zero.mpr nn
 have f:=slice i r t w x fg
  q j k n o (by omega) hh (flatSpaced i)
 refine ⟨z⁻¹*a.coeff m,z⁻¹*b.coeff m,z⁻¹*c.coeff m,z⁻¹*d.coeff m,z⁻¹*g.coeff m,?_⟩;have nz:C z⁻¹*C z=(1:F[X]):=by rw[<-map_mul,inv_mul_cancel₀ zn,map_one]
 change C z*(p-e*y)=C (a.coeff m)*(e*s.v)+C (b.coeff m)*(e*(l*s.u))+
   C (c.coeff m)*(e*s.u)+C (d.coeff m)*(e*l)+C (g.coeff m)*e at f
 unfold linearPart;simp only[map_mul];linear_combination C z⁻¹*f-(p-e*y)*nz
private lemma isolate {P:F[X]->Prop} {k:ℕ}(d:0<k)(c:Spaced P (2*k))
 {r u v:F[X]}(a:u.natDegree=k)(f:P r)(g:P v)(b:r+v*u=0):r=0 /\ v=0:=by
 by_cases z:v=0
 .exact ⟨by simpa [z] using b,z⟩
 have un:u≠0:=by intro i;rw[i,natDegree_zero]at a;omega
 have h:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left b);rw[natDegree_neg,natDegree_mul z un,a] at h;obtain ⟨x,hx⟩:=c f;obtain ⟨y,hy⟩:=c g
 have e:k*(2*x)=k*(2*y+1):=by
  rw[hx,hy] at h;linear_combination h
 have:=Nat.eq_of_mul_eq_mul_left d e;omega
lemma uniqueRows {a b c d e:F[X]}(q:Flat a)(g:Flat b)(n:Flat c)(o:Flat d)(p:Flat e)(f:linearPart s a b c d e=0):a=0 /\ b=0 /\ c=0 /\ d=0 /\ e=0:=by
 have h1:=close1 l;have r:Spaced (L1 l) 64:=Spaced.down (d:=64) (by decide) flatSpaced l s.dl
 have u:L1 l (e+d*l):=⟨_,_,p,o,rfl⟩;have v:L1 l (c+b*l):=⟨_,_,n,g,rfl⟩;have w:L2 s (e+d*l+(c+b*l)*s.u):=⟨_,_,u,v,rfl⟩;have z:L2 s a:=h1.lift (flatClosed.lift q l) s.u
 have h:e+d*l+(c+b*l)*s.u+a*s.v=0:=by
  unfold linearPart at f;linear_combination f
 obtain ⟨m,za⟩:=isolate (k:=16) (by decide) (uAmG s) s.dv w z h
 obtain ⟨i,j⟩:=isolate (k:=32) (by decide) r s.du u v m
 obtain ⟨ze,zd⟩:=isolate (k:=64) (by decide) flatSpaced s.dl p o i
 obtain ⟨zc,zb⟩:=isolate (k:=64) (by decide) flatSpaced s.dl n g j
 exact ⟨za,zb,zc,zd,ze⟩
variable [PerfectRing F 2]
private lemma diffFlat {x z:F[X]}(a:Flat x)(b:Flat z)(c:F):Flat (x-C c*z):=by
 rw[sub_eq_add_neg,CharTwo.neg_eq];exact flatClosed.add a (flatClosed.scale b c)
lemma forceRows {N a b c d g p e:F[X]}(f:Flat N)(m:Flat a)(n:Flat b)(o:Flat c)(q:Flat d)(t:Flat g)(nn:N≠0)(k:e≠0)(dy:y.natDegree=64)(z:p.natDegree<=33)(ed:e.natDegree<=1)(i:p*N=e*(y*N+linearPart s a b c d g)):
 ∃A D E G:F,a=C A*N /\ b=0 /\ c=C D*N /\ d=C E*N /\ g=C G*N /\
  p=e*(y+linearPart s (C A) 0 (C D) (C E) (C G)):=by
 obtain ⟨A,B,D,E,G,h⟩:=constantRows s f m n o q t nn dy z ed i
 have u:linearPart s a b c d g=linearPart s (C A) (C B) (C D) (C E) (C G)*N:=by
  apply mul_left_cancel₀ k;linear_combination N*h-i
 have w:linearPart s (a-C A*N) (b-C B*N) (c-C D*N) (d-C E*N) (g-C G*N)=0:=by
  unfold linearPart at u ⊢;linear_combination u
 obtain ⟨z1,z2,z3,z4,z5⟩:=uniqueRows s (diffFlat m f A) (diffFlat n f B)
  (diffFlat o f D) (diffFlat q f E) (diffFlat t f G) w
 have bz:B=0:=by
  by_contra nb
  have x:l≠0:=by intro ne;have:=s.dl;rw[ne,natDegree_zero] at this;omega
  have un:s.u≠0:=by intro ne;have:=s.du;rw[ne,natDegree_zero] at this;omega
  let r:=y+C A*s.v+C D*s.u+C E*l+C G
  have dr:r.natDegree<=64:=by
   unfold r;apply (natDegree_add_le _ _).trans;refine max_le ?_ (by simp)
   apply (natDegree_add_le _ _).trans;refine max_le ?_ ((natDegree_C_mul_le _ _).trans s.dl.le);apply (natDegree_add_le _ _).trans;refine max_le ?_ ((natDegree_C_mul_le _ _).trans (by rw[s.du];decide))
   exact (natDegree_add_le _ _).trans (max_le dy.le ((natDegree_C_mul_le _ _).trans (by rw[s.dv];decide)))
  have br:(C B*(l*s.u)).natDegree=96:=by
   rw[natDegree_mul (C_ne_zero.mpr nb) (mul_ne_zero x un),natDegree_C,
    natDegree_mul x un,s.dl,s.du]
  have bound:(r+C B*(l*s.u)).natDegree=96:=
   (natDegree_add_eq_right_of_natDegree_lt (by omega)).trans br
  have aa:r+C B*(l*s.u)≠0:=by intro j;rw[j,natDegree_zero] at bound;omega
  have hh:p=e*(r+C B*(l*s.u)):=by
   unfold r;unfold linearPart at h;linear_combination h
  rw[hh,natDegree_mul k aa,bound] at z;omega
 rw[bz,map_zero] at h z2;rw[zero_mul,sub_zero] at z2;exact ⟨A,D,E,G,sub_eq_zero.mp z1,z2,sub_eq_zero.mp z3,sub_eq_zero.mp z4,sub_eq_zero.mp z5,h⟩
private def k2 (a b c:F[X]):F[X]:=c+b*C s.a+a*(C s.a)^2
private def k1 (a b c d:F[X]):F[X]:=d+a*C s.b+b*s.q^128+k2 s a b c*C s.a
private def k0 (a b c g:F[X]):F[X]:=g+a*(s.q^128)^2+k2 s a b c*s.q^128
lemma fourthLinear (a b c d g:F[X]):
 fourth a b c d g l 1=
  linearPart s a b (k2 s a b c+a*C s.c) (k1 s a b c d) (k0 s a b c g):=by
 unfold fourth linearPart k1 k0 k2;linear_combination a*lfour s+(b*l+c+b*C s.a+a*(C s.a)^2)*s.low
private lemma flatRight {a:F[X]}(c:Flat a)(b:F):Flat (a*C b):=by
 rw[mul_comm];exact flatClosed.scale c b
include s in
lemma leadingRows {N a b c d g p e:F[X]}(v:Flat N)(f:Flat a)(i:Flat b)(w:Flat c)(x:Flat d)(z:Flat g)(nn:N≠0)(t:e≠0)(dy:y.natDegree=64)(pd:p.natDegree<=33)(r:e.natDegree<=1)(k:p*N=e*(y*N+fourth a b c d g l 1)):
 ∃A D E:F,a=C A*N /\ b=0 /\ c=C D*N /\ d=C E*N /\ ∃P:F[X],p=e*P:=by
 rw[fourthLinear s] at k;have h:Flat (s.q^128):=⟨_,rfl⟩
 have j:Flat (k2 s a b c):=by
  unfold k2;rw[<-map_pow];exact flatClosed.add (flatClosed.add w (flatRight i s.a)) (flatRight f (s.a^2))
 have o:=flatClosed.add j (flatRight f s.c)
 have n:Flat (k1 s a b c d):=flatClosed.add
  (flatClosed.add (flatClosed.add x (flatRight f s.b)) (flatClosed.sc i h)) (flatRight j s.a)
 have m:Flat (k0 s a b c g):=by
  unfold k0;rw[_root_.sq]
  exact flatClosed.add (flatClosed.add z (flatClosed.sc f (flatClosed.sc h h)))
    (flatClosed.sc j h)
 obtain ⟨A,D,E,G,za,zb,zc,zd,_,jp⟩:=
  forceRows s v f i o n m nn t dy pd r k
 refine ⟨A,D-A*s.c-A*s.a^2,E-A*s.b-(D-A*s.c)*s.a,za,zb,?_,?_,_,jp⟩
 .unfold k2 at zc
  simp only[map_sub,map_mul,map_pow];linear_combination zc-(C s.c+(C s.a)^2)*za-C s.a*zb
 .unfold k1 at zd
  simp only[map_sub,map_mul];linear_combination zd-C s.a*zc-(C s.b-C s.c*C s.a)*za-s.q^128*zb
lemma uCbU (η:BF64 →+* F) {N a b c d g p e:F[X]}(s:Flat N)(t:Flat a)(v:Flat b)(w:Flat c)(x:Flat d)(fg:Flat g)(k:N≠0)(f:e≠0)(m:p.natDegree<=33)(r:e.natDegree<=1)(j:p*N=e*(linear η base52*N+fourth a b c d g (linear η low5) 1))(top:N*(e^128)^4*(linear η top52)^128+fourth a b c d g (p^128) (e^128)=0):
 False:=by
 let l:=linear η low5;let y:=linear η base52;let h:=linear η top52
 obtain ⟨A,D,E,za,zb,zc,zd,P,jp⟩:=
  leadingRows (basis η) s t v w x fg k f
   (udv η base52 6 (by decide) (by decide +kernel)) m r j
 have n:P.natDegree<64:=by
  by_cases z:P=0
  .rw[z,natDegree_zero];decide
  rw[jp,natDegree_mul f z] at m;omega
 have i:P*N=y*N+fourth a b c d g l 1:=by
  apply mul_left_cancel₀ f;rw[<-mul_assoc,<-jp];exact j
 have z2:N*h^128+fourth a b c d g (P^128) 1=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 (pow_ne_zero 128 f));rw[jp,mul_pow] at top;rw[mul_zero];unfold h fourth;unfold fourth at top;linear_combination top
 refine avoidAdditive η (Q:=l+P^128) (d:=E) (c:=D) (a:=A) n rfl ?_;rw[ukN.split];change P=y+h^128+C E*(l+P^128)+C D*(l+P^128)^2+C A*(l+P^128)^4
 have zz:N*h^128=fourth a b c d g (P^128) 1:=
  (eq_neg_of_add_eq_zero_left z2).trans (CharTwo.neg_eq _)
 rw[za,zb,zc,zd] at i zz;have o:(l+P^128)^2=l^2+(P^128)^2:=add_pow_char_pow _ _ 2 1;have q:(l+P^128)^4=l^4+(P^128)^4:=add_pow_char_pow _ _ 2 2;rw[o,q];apply mul_left_cancel₀ k;unfold fourth at i zz;linear_combination i-zz-(C E*P^128+C D*(P^128)^2+C A*(P^128)^4)*CharTwo.add_self_eq_zero N
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 10000000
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
 have d:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e;exact ⟨z,(mul_eq_zero.mp e).resolve_right d⟩
private lemma separate {j i h g f d c b a x y:F[X]}(e:IsCoprime y x)(dy:1600<y.natDegree)(k:j.natDegree<=1600)(l:i.natDegree<=1600)(m:h.natDegree<=1600)(n:g.natDegree<=1600)(o:f.natDegree<=1600)(p:d.natDegree<=1600)(q:c.natDegree<=1600)(s:b.natDegree<=1600)(v:a.natDegree<=1600)(t:j*x^8+i*x^7*y+h*x^6*y^2+g*x^5*y^3+f*x^4*y^4+d*x^3*y^5+c*x^2*y^6+b*x*y^7+a*y^8=0):
 j=0/\i=0/\h=0/\g=0/\f=0/\d=0/\c=0/\b=0/\a=0:=by
 obtain ⟨zb0,z⟩:=single (r:=i*x^7+h*x^6*y+g*x^5*y^2+f*x^4*y^3+d*x^3*y^4+c*x^2*y^5+b*x*y^6+a*y^7) e dy k 8 (by linear_combination t)
 obtain ⟨zb1,z⟩:=single (r:=h*x^6+g*x^5*y+f*x^4*y^2+d*x^3*y^3+c*x^2*y^4+b*x*y^5+a*y^6) e dy l 7 (by linear_combination z)
 obtain ⟨zb2,z⟩:=single (r:=g*x^5+f*x^4*y+d*x^3*y^2+c*x^2*y^3+b*x*y^4+a*y^5) e dy m 6 (by linear_combination z)
 obtain ⟨zb3,z⟩:=single (r:=f*x^4+d*x^3*y+c*x^2*y^2+b*x*y^3+a*y^4) e dy n 5 (by linear_combination z)
 obtain ⟨zb4,z⟩:=single (r:=d*x^3+c*x^2*y+b*x*y^2+a*y^3) e dy o 4 (by linear_combination z)
 obtain ⟨zb5,z⟩:=single (r:=c*x^2+b*x*y+a*y^2) e dy p 3 (by linear_combination z)
 obtain ⟨zb6,z⟩:=single (r:=b*x+a*y) e dy q 2 (by linear_combination z)
 obtain ⟨zb7,z⟩:=single (r:=a) e dy s 1 (by linear_combination z)
 exact ⟨zb0,zb1,zb2,zb3,zb4,zb5,zb6,zb7,z⟩
lemma uDc7 {a b c d e f g h i j k m n o p q r s t v x y:F[X]}(cp:IsCoprime y x)(aw:1600<max x.natDegree y.natDegree)(aa:a.natDegree<=800)(ab:b.natDegree<=800)(ac:c.natDegree<=800)(ad:d.natDegree<=800)(ae:e.natDegree<=800)(af:f.natDegree<=800)(ag:g.natDegree<=800)(ah:h.natDegree<=800)(ai:i.natDegree<=800)(aj:j.natDegree<=800)(ak:k.natDegree<=800)(al:m.natDegree<=800)(am:n.natDegree<=800)(an:o.natDegree<=800)(ao:p.natDegree<=800)(ap:q.natDegree<=800)(aq:r.natDegree<=800)(ar:s.natDegree<=800)(au:t.natDegree<=800)(av:v.natDegree<=800)(eq:fourth a b c d e x y*fourth q r s t v x y=fourth f g h i j x y*fourth k m n o p x y)(l:F[X]):
 fourth a b c d e l 1*fourth q r s t v l 1=fourth f g h i j l 1*fourth k m n o p l 1:=by
 unfold fourth at *;let w:=(a*q)-(f*k)
 have h0:w.natDegree<=1600:=by
  unfold w;exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add aa ap)) (natDegree_mul_le.trans (Nat.add_le_add af ak)))
 let q1:=(a*r+b*q)-(f*m+g*k)
 have h1:q1.natDegree<=1600:=by
  unfold q1;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add aa aq)) (natDegree_mul_le.trans (Nat.add_le_add ab ap)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add af al)) (natDegree_mul_le.trans (Nat.add_le_add ag ak)))))
 let q2:=(a*s+b*r+c*q)-(f*n+g*m+h*k)
 have h2:q2.natDegree<=1600:=by
  unfold q2;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add aa ar)) (natDegree_mul_le.trans (Nat.add_le_add ab aq)))) (natDegree_mul_le.trans (Nat.add_le_add ac ap)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add af am)) (natDegree_mul_le.trans (Nat.add_le_add ag al)))) (natDegree_mul_le.trans (Nat.add_le_add ah ak)))))
 let q3:=(a*t+b*s+c*r+d*q)-(f*o+g*n+h*m+i*k)
 have h3:q3.natDegree<=1600:=by
  unfold q3;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add aa au)) (natDegree_mul_le.trans (Nat.add_le_add ab ar)))) (natDegree_mul_le.trans (Nat.add_le_add ac aq)))) (natDegree_mul_le.trans (Nat.add_le_add ad ap)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add af an)) (natDegree_mul_le.trans (Nat.add_le_add ag am)))) (natDegree_mul_le.trans (Nat.add_le_add ah al)))) (natDegree_mul_le.trans (Nat.add_le_add ai ak)))))
 let q4:=(a*v+b*t+c*s+d*r+e*q)-(f*p+g*o+h*n+i*m+j*k)
 have h4:q4.natDegree<=1600:=by
  unfold q4;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add aa av)) (natDegree_mul_le.trans (Nat.add_le_add ab au)))) (natDegree_mul_le.trans (Nat.add_le_add ac ar)))) (natDegree_mul_le.trans (Nat.add_le_add ad aq)))) (natDegree_mul_le.trans (Nat.add_le_add ae ap)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add af ao)) (natDegree_mul_le.trans (Nat.add_le_add ag an)))) (natDegree_mul_le.trans (Nat.add_le_add ah am)))) (natDegree_mul_le.trans (Nat.add_le_add ai al)))) (natDegree_mul_le.trans (Nat.add_le_add aj ak)))))
 let q5:=(b*v+c*t+d*s+e*r)-(g*p+h*o+i*n+j*m)
 have h5:q5.natDegree<=1600:=by
  unfold q5;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ab av)) (natDegree_mul_le.trans (Nat.add_le_add ac au)))) (natDegree_mul_le.trans (Nat.add_le_add ad ar)))) (natDegree_mul_le.trans (Nat.add_le_add ae aq)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ag ao)) (natDegree_mul_le.trans (Nat.add_le_add ah an)))) (natDegree_mul_le.trans (Nat.add_le_add ai am)))) (natDegree_mul_le.trans (Nat.add_le_add aj al)))))
 let q6:=(c*v+d*t+e*s)-(h*p+i*o+j*n)
 have h6:q6.natDegree<=1600:=by
  unfold q6;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ac av)) (natDegree_mul_le.trans (Nat.add_le_add ad au)))) (natDegree_mul_le.trans (Nat.add_le_add ae ar)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ah ao)) (natDegree_mul_le.trans (Nat.add_le_add ai an)))) (natDegree_mul_le.trans (Nat.add_le_add aj am)))))
 let q7:=(d*v+e*t)-(i*p+j*o)
 have h7:q7.natDegree<=1600:=by
  unfold q7;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ad av)) (natDegree_mul_le.trans (Nat.add_le_add ae au)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ai ao)) (natDegree_mul_le.trans (Nat.add_le_add aj an)))))
 let q8:=(e*v)-(j*p)
 have h8:q8.natDegree<=1600:=by
  unfold q8;exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add ae av)) (natDegree_mul_le.trans (Nat.add_le_add aj ao)))
 have z:w=0/\q1=0/\q2=0/\q3=0/\q4=0/\q5=0/\q6=0/\q7=0/\q8=0:=by
  rcases lt_max_iff.mp aw with u|u
  .obtain ⟨z8,z7,z6,z5,z4,z3,z2,z1,z0⟩:=separate cp.symm u h8 h7 h6 h5 h4 h3 h2 h1 h0 (by
    unfold w q1 q2 q3 q4 q5 q6 q7 q8;linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8⟩
  apply separate cp u h0 h1 h2 h3 h4 h5 h6 h7 h8;unfold w q1 q2 q3 q4 q5 q6 q7 q8;linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8⟩:=z;unfold w at z0;unfold q1 at z1;unfold q2 at z2;unfold q3 at z3;unfold q4 at z4;unfold q5 at z5;unfold q6 at z6;unfold q7 at z7;unfold q8 at z8;linear_combination l^8*z0+l^7*z1+l^6*z2+l^5*z3+l^4*z4+l^3*z5+l^2*z6+l*z7+z8
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 10000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open uoI
lemma upO (i:ℕ)(p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n;rw[coeff_residue,coeff_mul,coeff_mul];split_ifs with h
 .apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
  by_cases z:(q^128).coeff v=0
  .rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 7 v z;norm_num at hk;rw[coeff_residue,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero;rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
 by_cases z:(q^128).coeff v=0
 .rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 7 v z;norm_num at hk;rw[coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]
private lemma rootAux [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp;obtain ⟨b,eb⟩:=hq;exact ⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases e:n%128=i
  .have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    .subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c;have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7;refine ⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/128*128=n by omega]
  refine ⟨0,?_⟩;rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  .subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
lemma uoY [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p;refine ⟨q,e,?_⟩
 by_cases a:q=0
 .simp[a]
 have bound:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ a),
  natDegree_X_pow,natDegree_pow] at bound
 omega
lemma uBDj (p:F[X]):(∑i ∈ Finset.range 128,residue 128 i p)=p:=by
 ext k;rw[finsetSum_coeff];simp only[coeff_residue];rw[Finset.sum_ite_eq];exact if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
private lemma pickIndex {b c d e f l:F[X]}(g:fourth b c d e f l 1≠0):
 ∃i:ℕ,fourth (residue 128 i b) (residue 128 i c) (residue 128 i d) (residue 128 i e) (residue 128 i f) l 1≠0:=by
 by_contra! h
 apply g;have a:=Finset.sum_eq_zero (s:=Finset.range 128) (fun i _=>h i)
 unfold fourth at a ⊢;simp only[Finset.sum_add_distrib,<-Finset.sum_mul,uBDj] at a;exact a
private lemma project {a b c d f g h j k l:F[X]} {i:ℕ}(p e:F[X])(q:residue 128 i a=Polynomial.X^i*g^128)(r:residue 128 i b=Polynomial.X^i*h^128)(s:residue 128 i c=Polynomial.X^i*j^128)(t:residue 128 i d=Polynomial.X^i*k^128)(v:residue 128 i f=Polynomial.X^i*l^128):
 residue 128 i (fourth a b c d f (p^128) (e^128))=
  Polynomial.X^i*fourth (g^128) (h^128) (j^128) (k^128) (l^128) (p^128) (e^128):=by
 have m (u:F[X]):(u^128)^2=(u^2)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have n (u:F[X]):(u^128)^3=(u^3)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have o (u:F[X]):(u^128)^4=(u^4)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 unfold fourth;rw[residue_add,residue_add,residue_add,residue_add,m p,m e,n p,n e,o p,o e,upO,upO,upO,upO,upO,upO,upO,upO,q,r,s,t,v];ring
lemma uDAS [PerfectRing F 2](η:BF64 →+* F) {a b c d f j k m n o p e:F[X]}(en:e≠0)(cp:IsCoprime (e^128) (p^128))(top:1600<max (p^128).natDegree (e^128).natDegree)(aa:a.natDegree<=800)(ab:b.natDegree<=800)(ac:c.natDegree<=800)(ad:d.natDegree<=800)(ae:f.natDegree<=800)(af:j.natDegree<=800)(ag:k.natDegree<=800)(ah:m.natDegree<=800)(ai:n.natDegree<=800)(aj:o.natDegree<=800)(w:fourth a b c d f (linear η low5) 1≠0)(eq:fourth a b c d f (p^128) (e^128)*(linear η top52)^128+
  fourth j k m n o (p^128) (e^128)=0)(ak:p*fourth a b c d f (linear η low5) 1=e*(linear η base52*fourth a b c d f (linear η low5) 1+
  fourth j k m n o (linear η low5) 1)):
 (∃i:ℕ,p.natDegree=e.natDegree+4*i /\ 0 < i) /\
 (p.natDegree<=33 -> e.natDegree<=1 -> a=0 -> b=0 -> c=0 -> d=0 -> False):=by
 let l:=linear η low5;let y:=linear η base52;let h:=linear η top52;obtain ⟨i,hi⟩:=pickIndex w;obtain ⟨a0,ea0,da0⟩:=uoY i a;obtain ⟨a1,ea1,da1⟩:=uoY i b;obtain ⟨a2,ea2,da2⟩:=uoY i c;obtain ⟨a3,ea3,da3⟩:=uoY i d;obtain ⟨a4,ea4,da4⟩:=uoY i f;obtain ⟨b0,eb0,db0⟩:=uoY i j;obtain ⟨b1,eb1,db1⟩:=uoY i k;obtain ⟨b2,eb2,db2⟩:=uoY i m;obtain ⟨b3,eb3,db3⟩:=uoY i n;obtain ⟨b4,eb4,db4⟩:=uoY i o;let M:=fourth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128);let T:=fourth (b0^128) (b1^128) (b2^128) (b3^128) (b4^128)
 have s:M l 1 ≠ 0:=by
  rw[ea0,ea1,ea2,ea3,ea4] at hi;intro t;apply hi;unfold M fourth at t;unfold fourth;unfold l at t;linear_combination Polynomial.X^i*t
 have up:M (p^128) (e^128)*h^128+T (p^128) (e^128)=0:=by
  have q:=congrArg (residue 128 i) eq;have rz:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,upO,project _ _ ea0 ea1 ea2 ea3 ea4,project _ _ eb0 eb1 eb2 eb3 eb4,
    rz,mul_assoc,<-mul_add] at q
  exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have pe:fourth a b c d f l 1*T l 1=fourth j k m n o l 1*M l 1:=by
  unfold M T
  apply uDc7 cp top aa ab ac ad ae af ag ah ai aj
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
  linear_combination fourth a b c d f (p^128) (e^128)*up-
    fourth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (p^128) (e^128)*eq
 have r:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ w;change fourth a b c d f l 1*_= fourth a b c d f l 1*_;unfold l at pe ⊢;unfold y;linear_combination M (linear η low5) 1*ak-e*pe
 refine ⟨jump4 (basis η) (tail η) (fourthSmall (basis η) ⟨a0,rfl⟩ ⟨a1,rfl⟩ ⟨a2,rfl⟩ ⟨a3,rfl⟩ ⟨a4,rfl⟩)
  (fourthSmall (basis η) ⟨b0,rfl⟩ ⟨b1,rfl⟩ ⟨b2,rfl⟩ ⟨b3,rfl⟩ ⟨b4,rfl⟩) s en r,?_⟩
 intro pd ed z0 z1 z2 z3
 have t0:a0^128=0:=by
  rw[z0] at ea0;have g:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[g] at ea0;exact (mul_eq_zero.mp ea0.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have t1:a1^128=0:=by
  rw[z1] at ea1;have g:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[g] at ea1;exact (mul_eq_zero.mp ea1.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have t2:a2^128=0:=by
  rw[z2] at ea2;have g:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[g] at ea2;exact (mul_eq_zero.mp ea2.symm).resolve_left (pow_ne_zero i X_ne_zero)
 have t3:a3^128=0:=by
  rw[z3] at ea3;have g:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[g] at ea3;exact (mul_eq_zero.mp ea3.symm).resolve_left (pow_ne_zero i X_ne_zero)
 unfold M fourth at s;unfold M at r up
 have v (x y:F[X]):fourth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) x y=a4^128*y^4:=by
  unfold fourth;rw[t0,t1,t2,t3];ring
 rw[v,one_pow,mul_one] at r;rw[v] at up;rw[t0,t1,t2,t3] at s;have n4:a4^128≠0:=by intro z;apply s;rw[z];ring
 exact uCbU η ⟨a4,rfl⟩ ⟨b0,rfl⟩ ⟨b1,rfl⟩ ⟨b2,rfl⟩ ⟨b3,rfl⟩ ⟨b4,rfl⟩ n4 en pd ed r up
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 6500000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma trans4 (a b c d g l x z:F[X]):
 fourth a b c d g (l*z+x) z=
 fourth a b (b*l+c) (b*l^2+d) (fourth a b c d g l 1) x z:=by
 have e:(l*z+x)^2=(l*z)^2+x^2:=CharTwo.add_sq _ _
 have f:(l*z+x)^4=(l*z)^4+x^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,e,CharTwo.add_sq,pow_mul,pow_mul]
 unfold fourth;rw[f,pow_succ (l*z+x) 2,e];ring
private lemma back4 (a b c d g l:F[X]):
 fourth a b (b*l+c) (b*l^2+d) (fourth a b c d g l 1) l 1=g:=by
 have s:=trans4 a b c d g l l 1;rw[mul_one,CharTwo.add_self_eq_zero] at s
 simpa only [fourth,zero_pow (by decide:(4:ℕ)≠0),zero_pow (by decide:(3:ℕ)≠0),
  zero_pow (by decide:(2:ℕ)≠0),mul_zero,zero_mul,zero_add,one_pow,mul_one] using s.symm
private lemma along4 (a b c d g u v w r t x z y:F[X]):
 fourth (y*a+u) (y*b+v) (y*c+w) (y*d+r) (y*g+t) x z=
 y*fourth a b c d g x z+fourth u v w r t x z:=by
 unfold fourth;ring
private lemma dims4 {a b c d g l:F[X]}(e:l.natDegree=64)(j:a.natDegree<=297)(db:b.natDegree<=297)(k:c.natDegree<=297)(m:d.natDegree<=297)(n:g.natDegree<=297):
 a.natDegree<=553 /\ b.natDegree<=553 /\ (b*l+c).natDegree<=553 /\
 (b*l^2+d).natDegree<=553 /\ (fourth a b c d g l 1).natDegree<=553:=by
 have f:(l^2).natDegree=128:=by rw[natDegree_pow,e]
 have h:(l^3).natDegree=192:=by rw[natDegree_pow,e]
 have i:(l^4).natDegree=256:=by rw[natDegree_pow,e]
 refine ⟨by omega,by omega,?_,?_,?_⟩
 .exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 .exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 simp only[fourth,one_pow,mul_one];apply (natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) (by omega)
 all_goals apply natDegree_mul_le.trans;omega
lemma uDjZ [PerfectRing F 2](η:BF64 →+* F)
 {a b c d g u v w r t p e:F[X]}(en:e≠0)(x:IsCoprime (e^128) (p^128))(top:1600<max (p^128).natDegree (e^128).natDegree)(z:a.natDegree<=297)(db:b.natDegree<=297)(dc:c.natDegree<=297)(dd:d.natDegree<=297)(dg:g.natDegree<=297)(du:u.natDegree<=297)(dv:v.natDegree<=297)(dw:w.natDegree<=297)(dr:r.natDegree<=297)(dt:t.natDegree<=297)(aa:g≠0)(k:linear η high5*fourth a b c d g (linear η low5*e^128+p^128) (e^128)+
  fourth u v w r t (linear η low5*e^128+p^128) (e^128)=0)(q:p*g=e*t):
 (∃i:ℕ,p.natDegree=e.natDegree+4*i /\ 0 < i) /\
 (p.natDegree<=33 -> e.natDegree<=1 -> a=0 -> b=0 -> c=0 -> d=0 -> False):=by
 let l:=linear η low5;let y:=linear η base52;let s:=basis η;have f:=dims4 s.dl z db dc dd dg;have h:=dims4 s.dl du dv dw dr dt
 have bound {m n:F[X]} (hm:m.natDegree<=553) (hn:n.natDegree<=553):
   (y*m+n).natDegree<=800:=by
  have dy:y.natDegree=64:=udv η base52 6 (by decide) (by decide +kernel)
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have o:fourth a b (b*l+c) (b*l^2+d) (fourth a b c d g l 1) l 1≠0:=by rwa[back4]
 have j:=uDAS η en x top
   (f.1.trans (by decide)) (f.2.1.trans (by decide)) (f.2.2.1.trans (by decide))
   (f.2.2.2.1.trans (by decide)) (f.2.2.2.2.trans (by decide))
   (bound f.1 h.1) (bound f.2.1 h.2.1) (bound f.2.2.1 h.2.2.1)
   (bound f.2.2.2.1 h.2.2.2.1) (bound f.2.2.2.2 h.2.2.2.2) o
 specialize j (by
  rw[ukN.split η,trans4,trans4 u v w r t] at k;rw[along4];unfold y;linear_combination k) (by
  rw[along4,back4,back4];unfold y;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add];exact q)
 refine ⟨j.1,?_⟩;intro pd ed za zb zc zd;exact j.2 pd ed za zb (by simp[zb,zc]) (by simp[zb,zd])
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial R67
noncomputable section
variable {F:Type} [Field F]
private def band (d s n:ℕ)(x:F[X]):Prop:=
 x=0 \/ ∃i c:ℕ,i<=n /\ c<=297 /\ x.natDegree=d+i*s+c
private lemma top {d s n:ℕ}(j:297<s) {a b:F[X]}(f:a=0\/∃c:ℕ,c<=297/\a.natDegree=d+(n+1)*s+c)(e:band d s n b):band d s (n+1) (a+b):=by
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
open J65
private lemma pair65 {a b u v:F[X]}(un:u≠0)(c:IsCoprime u v)(d:297<u.natDegree)(db:b.natDegree<=297)(e:a*u+b*v=0):a=0/\b=0:=by
 have f:u∣b:=c.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr d) ((natDegree_le_of_dvd f bn).trans db)
 rw[z,zero_mul,add_zero] at e;exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩
private lemma u1A {a b c u v:F[X]}(un:u≠0)(f:IsCoprime u v)(h:297<u.natDegree)(db:b.natDegree<=297)(j:c.natDegree<=297)(d:form65 a b c u v=0):a=0/\b=0/\c=0:=by
 unfold form65 at d
 have i:u∣c:=(f.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination d⟩
 have g:c=0:=by
  by_contra nz
  exact (not_le.mpr h) ((natDegree_le_of_dvd i nz).trans j)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ un;rw[g] at d;linear_combination d
 obtain ⟨aa,bb⟩:=pair65 un f h db e;exact ⟨aa,bb,g⟩
lemma uABy {a b c d u v:F[X]}(un:u≠0)(g:IsCoprime u v)(h:297<u.natDegree)(db:b.natDegree<=297)(k:c.natDegree<=297)(l:d.natDegree<=297)(f:cube a b c d u v=0):a=0/\b=0/\c=0/\d=0:=by
 unfold cube at f
 have j:u∣d:=(g.pow_right (n:=3)).dvd_of_dvd_mul_right
  ⟨-(a*u^2+b*u*v+c*v^2),by linear_combination f⟩
 have i:d=0:=by
  by_contra nz
  exact (not_le.mpr h) ((natDegree_le_of_dvd j nz).trans l)
 have e:form65 a b c u v=0:=by
  apply mul_right_cancel₀ un;unfold form65;rw[i] at f;linear_combination f
 obtain ⟨aa,bb,cc⟩:=u1A un g h db k e;exact ⟨aa,bb,cc,i⟩
private lemma sizes {a b c d g u v:F[X]} {s:ℕ}(e:297<s)(un:u≠0)(f:v≠0)(l:u.natDegree=v.natDegree+s)(h:a.natDegree<=297)(db:b.natDegree<=297)(i:c.natDegree<=297)(j:d.natDegree<=297)(k:g.natDegree<=297):
 band (4*v.natDegree) s 4 (fourth a b c d g u v):=by
 unfold fourth;rw[add_assoc,add_assoc,add_assoc];apply top (n:=3) e
 .by_cases z:a=0
  .left;rw[z,zero_mul]
  right;refine ⟨_,h,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=2) e
 .by_cases z:b=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) f,
    natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=1) e
 .by_cases z:c=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,i,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) (pow_ne_zero _ f),
    natDegree_mul z (pow_ne_zero _ un),natDegree_pow,natDegree_pow];omega
 apply top (n:=0) e
 .by_cases z:d=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,j,?_⟩
  rw[natDegree_mul (mul_ne_zero z un) (pow_ne_zero _ f),natDegree_mul z un,natDegree_pow];omega
 by_cases z:g=0
 .left;rw[z,zero_mul]
 right;refine ⟨0,_,le_rfl,k,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ f),natDegree_pow];omega
private lemma clash {i m n d a b:ℕ}(g:1 <= i)(ui:i<=8)(h:m<=4)(j:n<=4)(e:a<=297)(f:b<=297)(c:16384+(d+m*(512*i)+a)=d+n*(512*i)+b):i=8/\m=0:=by
 interval_cases i <;>omega
lemma avoid4 {a b c d g A B C₀ D G u v h:F[X]}(un:u≠0)(s:v≠0)(k:IsCoprime u v)(q:h.natDegree=16384)(du:u.natDegree<=4224)(big:297<u.natDegree)(da:a.natDegree<=297)(db:b.natDegree<=297)(l:c.natDegree<=297)(o:d.natDegree<=297)(p:g.natDegree<=297)(dA:A.natDegree<=297)(dB:B.natDegree<=297)(dC:C₀.natDegree<=297)(dD:D.natDegree<=297)(dG:G.natDegree<=297)(y:g≠0)(e:h*fourth a b c d g u v+fourth A B C₀ D G u v=0)(x:∃i:ℕ,u.natDegree=v.natDegree+512*i/\0 < i)(w:v.natDegree<=128 -> a=0 -> b=0 -> c=0 -> d=0 -> False):False:=by
 obtain ⟨i,di,pos⟩:=x;have r:h≠0:=by intro z;rw[z,natDegree_zero] at q;omega
 have f:fourth a b c d g u v≠0:=by
  intro z;unfold fourth at z
  have ab:u∣g:=(k.pow_right (n:=4)).dvd_of_dvd_mul_right
    ⟨-(a*u^3+b*u^2*v+c*u*v^2+d*v^3),by linear_combination z⟩
  exact (not_le.mpr big) ((natDegree_le_of_dvd ab y).trans p)
 have zz:fourth A B C₀ D G u v≠0:=by
  intro z;rw[z,add_zero] at e;exact mul_ne_zero r f e
 obtain ⟨m,aa,hm,ha,ta⟩:=(sizes (by omega:297<512*i) un s di da db l o p).resolve_left f
 obtain ⟨n,bb,hn,hb,tb⟩:=(sizes (by omega:297<512*i) un s di dA dB dC dD dG).resolve_left zz
 have j:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left e);rw[natDegree_mul r f,natDegree_neg,q,ta,tb] at j;obtain ⟨hi,hm0⟩:=clash pos (by omega) hm hn ha hb j
 rw[hm0,zero_mul,add_zero] at ta
 have sm:(u*cube a b c d u v).natDegree<=4*v.natDegree+297:=by
  rw[show u*cube a b c d u v=fourth a b c d g u v-g*v^4 by unfold fourth cube;ring]
  have t:(g*v^4).natDegree<=4*v.natDegree+297:=by
   apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  exact (natDegree_sub_le _ _).trans (max_le (by omega) t)
 have z:cube a b c d u v=0:=by
  by_contra nz
  rw[natDegree_mul un nz] at sm;omega
 obtain ⟨za,zb,zc,zd⟩:=uABy un k big db l o z;exact w (by omega) za zb zc zd
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 5600000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma gap4 {h x y:F[X]}(b:h.natDegree=16384)(dy:y.natDegree<=16383)(a:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have d:h≠0:=by intro z;rw[z,natDegree_zero] at b;omega
  have c:h*x= -y:=eq_neg_of_add_eq_zero_left a;have dd:=natDegree_mul d nz;rw[c,natDegree_neg] at dd;omega
 exact ⟨zx,by simpa[zx] using a⟩
lemma uCb5 [PerfectRing F 2](η:BF64 →+* F) {S:Source F}
 {p a b c d g A B C₀ D G:F[X]}(f:Frame S 128 16384 (linear η high5) (linear η low5) p)(lo:4032<=S.U.natDegree)(hi:S.U.natDegree<=4224)(w:a.natDegree<=297)(db:b.natDegree<=297)(o:c.natDegree<=297)(q:d.natDegree<=297)(x:g.natDegree<=297)(r:A.natDegree<=297)(l:B.natDegree<=297)(m:C₀.natDegree<=297)(n:D.natDegree<=297)(s:G.natDegree<=297)(j:linear η high5*fourth a b c d g S.U (S.e^S.ℓ)+fourth A B C₀ D G S.U (S.e^S.ℓ)=0)(k:p*g=S.e*G):
 a=0/\b=0/\c=0/\d=0/\g=0/\A=0/\B=0/\C₀=0/\D=0/\G=0:=by
 let h:=linear η high5;let u:=S.U;let v:=S.e^S.ℓ;have vn:v≠0:=pow_ne_zero _ f.en;have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have y:h.natDegree=16384:=udv η high5 14 uhw.1 uhw.2;change h*fourth a b c d g u v+fourth A B C₀ D G u v=0 at j
 by_cases z:g=0
 .have zG:G=0:=by rw[z,mul_zero] at k;exact (mul_eq_zero.mp k.symm).resolve_left f.en
  have ac:h*cube a b c d u v+cube A B C₀ D u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un);unfold fourth at j;unfold cube;rw[z,zG] at j;linear_combination j
  have cap:(cube A B C₀ D u v).natDegree<=16383:=by
   have su:u.natDegree<=4224:=hi;have sv:v.natDegree<=4224:=by omega
   unfold cube;apply (natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_
   .apply natDegree_mul_le.trans
    rw[natDegree_pow];omega
   .apply natDegree_mul_le.trans
    have hh:(B*u^2).natDegree<=B.natDegree+(u^2).natDegree:=natDegree_mul_le;rw[natDegree_pow] at hh;omega
   .apply natDegree_mul_le.trans
    have hh:(C₀*u).natDegree<=C₀.natDegree+u.natDegree:=natDegree_mul_le;rw[natDegree_pow];omega
   .apply natDegree_mul_le.trans
    rw[natDegree_pow];omega
  obtain ⟨ab,de⟩:=gap4 y cap ac;obtain ⟨aa,bb,cc,dd'⟩:=uABy f.un f.redU (by omega) db o q ab
  obtain ⟨xx,yy,zz,ww⟩:=uABy f.un f.redU (by omega) l m n de
  exact ⟨aa,bb,cc,dd',z,xx,yy,zz,ww,zG⟩
 exfalso
 have cp:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm;rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a;exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have tr:linear η high5*fourth a b c d g (linear η low5*S.e^128+p^128) (S.e^128)+
   fourth A B C₀ D G (linear η low5*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at j;rwa[f.eu,f.len] at j
 obtain ⟨⟨i,di,pos⟩,small⟩:=uDjZ η f.en cp top w db o q x r l m n s z tr k;apply avoid4 f.un vn f.redU y hi (by omega) w db o q x r l m n s z j
 .exact ⟨i,by omega,pos⟩
 intro ev;exact small (by omega) (by omega)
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
private lemma uD03 (f:Frame S 128 16384 hiK loK p)(s:4032<=S.U.natDegree)(r:S.U.natDegree<=4224)(k:max S.e.natDegree p.natDegree<=33)
 {B:ℕ}(g:33+297<=B)(no:¬Witness S B)(w:Fin 5->Bool->K[X])(c:∀j i,(w j i).natDegree<=297)(d:(∑j:Fin 5,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(4-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ;change (∑j:Fin 5,(w j true+hiK*w j false)*v^j.val*S.U^(4-j.val))=0 at d;rw[Fin.sum_univ_castSucc,Fin.sum_univ_four] at d
 change (w 0 true+hiK*w 0 false)*v^0*S.U^4+
  (w 1 true+hiK*w 1 false)*v^1*S.U^3+(w 2 true+hiK*w 2 false)*v^2*S.U^2+
  (w 3 true+hiK*w 3 false)*v^3*S.U^1+(w 4 true+hiK*w 4 false)*v^4*S.U^0=0 at d
 have h:S.U∣w 4 true+hiK*w 4 false:=by
  apply (f.redU.pow_right (n:=4)).dvd_of_dvd_mul_right
  refine ⟨-((w 0 true+hiK*w 0 false)*S.U^3+(w 1 true+hiK*w 1 false)*v*S.U^2+
   (w 2 true+hiK*w 2 false)*v^2*S.U+(w 3 true+hiK*w 3 false)*v^3),?_⟩
  change _*v^4=_;linear_combination d
 have o:p*w 4 false=S.e*w 4 true:=by
  let a:=w 4 true;let b:=w 4 false;have l:=c 4 true;have db:=c 4 false;change a.natDegree<=297 at l;change b.natDegree<=297 at db;change S.U∣a+hiK*b at h;have d:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have m:S.e*a-p*b=0:=by
   by_contra ne
   apply no;apply f.witness;refine ⟨1,by decide,_,ne,?_,?_⟩
   .rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans k) l).trans g))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans k) db).trans g))))
   intro R _ _ σ x y nil hJ hU _;rw[pow_one] at nil;rw[nil,add_zero,d];obtain ⟨z,hz⟩:=h;rw[hz];change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_;rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp m).symm
 have q:hiK*fourth (w 0 false) (w 1 false) (w 2 false) (w 3 false) (w 4 false) S.U v+
   fourth (w 0 true) (w 1 true) (w 2 true) (w 3 true) (w 4 true) S.U v=0:=by
  unfold fourth;linear_combination d
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9⟩:=uCb5 ηK f s r
   (c 0 false) (c 1 false) (c 2 false) (c 3 false) (c 4 false)
   (c 0 true) (c 1 true) (c 2 true) (c 3 true) (c 4 true) q o
 intro j i
 fin_cases j <;> cases i
 .exact z0
 .exact z5
 .exact z1
 .exact z6
 .exact z2
 .exact z7
 .exact z3
 .exact z8
 .exact z4
 .exact z9
lemma Frame.uCGT (f:Frame S 128 16384 hiK loK p)(lo:4032<=S.U.natDegree)(hi:S.U.natDegree<=4224)(k n c r B:ℕ)(ek:k<=297)(aa:n=4)(ec:c<=33)(a:max S.e.natDegree p.natDegree<=c)(b:33+297<=B)(l:0<r)(ab:r<=128)(high:16384+k+n*S.U.natDegree<(B+1)*r)(d:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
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
  have z:=uD03 f lo hi (a.trans ec) b no w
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
