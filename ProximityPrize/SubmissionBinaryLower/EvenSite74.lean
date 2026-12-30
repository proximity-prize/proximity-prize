import ProximityPrize.SubmissionBinaryLower.EvenWeight74
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
open BetaKernel.Table
theorem R9R {k AE9 w a e G XP v i b p₀ c f:ℤ}
 (pl:MY.Place53 k AE9 w a e G XP v i b p₀ 0 0)
 (b0:0<=b) (bi:b<=i)
 (nn:0<=G) (hd:G%32=0) (hc:c=G-32*((G/32)%2))
 (km:(k-AE9+w)%16=0)
 (fl: -i<=f) (fr:f<=AE9) (fa:a-i-1<=2*f) (fs:f%2=e):
 Bxs i b v k AE9 e w a c (if 0<G then e else 0) G f:=by
 have CC0:=pl.basic
 have low:=pl.low
 have S:=pl.src
 have P:=pl.par
 refine ⟨?_,?_,⟨nn,hd,hc,km⟩,⟨fl,fr,fa,fs,by omega⟩,?_⟩
 .have:=pl.ADK
  have:=pl.so
  omega
 .by_cases h:v=1
  .exact .inr ⟨h,pl.three h⟩
  exact .inl (by omega)
 by_cases h:G=0
 .have z:=pl.zero h
  refine .inl ⟨h,if_neg (by omega),(pl.KX.AD1 h).1,?_,z.hw,?_,?_,?_⟩
  .by_cases h':i=1
   .exact .inr (z.src h')
   exact .inl (by omega)
  .rcases S with s|s
   .exact .inl s
   exact .inr (z.O1 s)
  .exact or_iff_not_imp_left.mpr (fun e=>z.neg (by omega))
  by_cases h':v=1
  .obtain ⟨he,hr,hw,hk⟩:=z.hv h'
   exact .inr ⟨he,hr,hw,or_iff_not_imp_left.mpr (fun e=>hk (by omega))⟩
  exact .inl (by omega)
 have hg:0<G:=by omega
 refine .inr ⟨by omega,if_pos hg,(pl.pos hg).1,?_⟩
 obtain t|t:=le_or_gt w (AE9+i)
 .exact .inl t
 exact .inr ⟨t,pl.AY9 (by omega) (by omega) (.inr t)⟩
theorem R9Q (data:A.AFC B r) (input:AaX A r) (J e:K[X])
 (Jn:J≠0) (en:e≠0) (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5))
 (DE3:E1y data 5)
 (x:L) {kind:ZR} (AGx:BYj D x kind)
 {m:ℤ} (pr:AIk kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 Bxs (oM D x) (uem D x) (udQ D x)
   n.tE (2*n.Xq+n.RE) n.RE
   (n.Np-n.W4) n.leading (uf0 5 J x)
   (if 0<n.Np then n.RE else 0) n.Np n.AVK:=by
 intro n
 obtain ⟨_,ai,av⟩:=AGx.site_values
 change AIk kind n at pr
 have hg:=uk9 5 J Jn x
 have hz:=uk9 5 e en x
 dsimp only at hg hz
 rw[<-lB] at hg
 rw[<-Zm] at hz
 have AQT:32∣n.Np:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
 have Ab2:32∣n.kU:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
 have hc:uf0 5 J x=n.Np-32*((n.Np/32)%2):=by
  change uf0 5 J x=
    ord x (ext (KT (A.WT B)))-((2^5:ℕ):ℤ)*(ord x (ext (KT (A.WT B)))/((2^5:ℕ):ℤ) % 2)
  have hd':((2^5:ℕ):ℤ)∣ord x (ext (KT (A.WT B))):=AQT
  rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
 have km:(n.tE-(2*n.Xq+n.RE)+
    (n.Np-n.W4))%16=0:=by
  have h:32∣2*(n.kU+n.tE-
   (2*n.Xq+n.RE)+(n.Np-n.W4)):=DE3 x m pr
  omega
 rw[ai,av]
 have one:=IEf (D:=D) x
 rw[ai] at one
 have BtH:0<=uem D x:=by unfold uem;split<;>decide
 have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.Kw input.ADn x
 rw[ai,av] at hs
 have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.Kw input.ADn x AGx 1 1 pr
 have AOE:=data.utH input.p2 input.q2 input.r2 1 1 x AGx pr input.bn input.qn direct
 rw[map_one,map_one,ord_one] at AOE
 have pl:=IlF pr hs AOE
 refine R9R pl BtH one pr.Awx
   (Int.dvd_iff_emod_eq_zero.mp AQT) hc km pr.uiX ?_ ?_ ?_
 .have ACX:=pr.A1b
  have AM1:=pr.AmH
  have BNz:=pr.Zd
  omega
 .have ACX:=pr.A1c
  have AM1:=pr.Avg
  have BNz:=pr.A0I
  omega
 have ACX:=pr.A7M
 have AM1:=pr.Zd
 omega
structure GSK (H i b v k r e w a c j G f:ℤ):Prop where
 base:0<=i/\0<=b/\b<=i/\0<=v/\v+i<=1/\ -i<=k/\0<=r/\0<=e/\e<=1/\0<=a/\2*w-r-6*i<=4*k/\4*v-3*i+b<=2*k-w
 three:v=0 \/(v=1/\ a=1/\w+4<=2*k/\1<=r)
 AVO:0<=G/\ G%H=0/\ c=G-H*((G/H)%2)/\ (k-r+w)%(H/2)=0
 fst: -i<=f/\ f<=r/\ a-i-1<=2*f/\ f%2=e/\ (r-f)%2=0
 BIa:(G=0/\ j=0/\ 2*w-2*i<=a/\ (i=0 \/e=0)/\ w<=r+i/\ (e=0 \/w<r)/\ (0<=w \/ -w<=k)/\
   (v=0 \/(e=0/\ 2<=r/\ w<=0/\ (0<=w \/1-w<=k)))) \/
   (H<=G/\ j=e/\ i+v<=e/\ (w<=r+i \/(r+i<w/\ w=2*G+a-r/\ w<=2*r+i-4*v/\ 5*w<=4*G+4*r-2*e+5*i+2)))
theorem O5Q {H k AE9 w a e G XP v i b p₀ c f:ℤ}
 (pl:MY.Place53 k AE9 w a e G XP v i b p₀ 0 0)
 (b0:0<=b) (bi:b<=i)
 (K3:32<=H) (O1:G=0\/H<=G) (nn:0<=G) (hd:G%H=0) (hc:c=G-H*((G/H)%2))
 (km:(k-AE9+w)%(H/2)=0)
 (fl: -i<=f) (fr:f<=AE9) (fa:a-i-1<=2*f) (fs:f%2=e):
 GSK H i b v k AE9 e w a c (if 0<G then e else 0) G f:=by
 have CC0:=pl.basic
 have low:=pl.low
 have S:=pl.src
 have P:=pl.par
 refine ⟨?_,?_,⟨nn,hd,hc,km⟩,⟨fl,fr,fa,fs,by omega⟩,?_⟩
 .have:=pl.ADK
  have:=pl.so
  omega
 .by_cases h:v=1
  .exact .inr ⟨h,pl.three h⟩
  exact .inl (by omega)
 by_cases h:G=0
 .have z:=pl.zero h
  refine .inl ⟨h,if_neg (by omega),(pl.KX.AD1 h).1,?_,z.hw,?_,?_,?_⟩
  .by_cases h':i=1
   .exact .inr (z.src h')
   exact .inl (by omega)
  .rcases S with s|s
   .exact .inl s
   exact .inr (z.O1 s)
  .exact or_iff_not_imp_left.mpr (fun e=>z.neg (by omega))
  by_cases h':v=1
  .obtain ⟨he,hr,hw,hk⟩:=z.hv h'
   exact .inr ⟨he,hr,hw,or_iff_not_imp_left.mpr (fun e=>hk (by omega))⟩
  exact .inl (by omega)
 have hg:0<G:=by omega
 refine .inr ⟨O1.resolve_left h,if_pos hg,(pl.pos hg).1,?_⟩
 obtain t|t:=le_or_gt w (AE9+i)
 .exact .inl t
 exact .inr ⟨t,pl.AY9 (by omega) (by omega) (.inr t)⟩
theorem O5P (data:A.AFC B r) (input:AaX A r) (j:ℕ) (ZU:5<=j) (J e:K[X])
 (Jn:J≠0) (en:e≠0) (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
 (DE3:E1y data j)
 (x:L) {kind:ZR} (AGx:BYj D x kind)
 {m:ℤ} (pr:AIk kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 GSK ((2^j:ℕ):ℤ) (oM D x) (uem D x) (udQ D x)
   n.tE (2*n.Xq+n.RE) n.RE
   (n.Np-n.W4) n.leading (uf0 j J x)
   (if 0<n.Np then n.RE else 0) n.Np n.AVK:=by
 intro n
 let H:ℤ:=((2^j:ℕ):ℤ)
 obtain ⟨_,ai,av⟩:=AGx.site_values
 change AIk kind n at pr
 have hg:=uk9 j J Jn x
 have hz:=uk9 j e en x
 dsimp only at hg hz
 rw[<-lB] at hg
 rw[<-Zm] at hz
 have AQT:H∣n.Np:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
 have Ab2:H∣n.kU:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
 have hc:uf0 j J x=n.Np-H*((n.Np/H)%2):=by
  change uf0 j J x=
    ord x (ext (KT (A.WT B)))-((2^j:ℕ):ℤ)*(ord x (ext (KT (A.WT B)))/((2^j:ℕ):ℤ) % 2)
  have hd':((2^j:ℕ):ℤ)∣ord x (ext (KT (A.WT B))):=AQT
  rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
 have km:(n.tE-(2*n.Xq+n.RE)+
    (n.Np-n.W4))%(H/2)=0:=by
  have h:H∣2*(n.kU+n.tE-
   (2*n.Xq+n.RE)+(n.Np-n.W4)):=DE3 x m pr
  let AM1:ℤ:=((2^(j-1):ℕ):ℤ)
  have jp:j-1+1=j:=by omega
  have K2:H=2*AM1:=by
   dsimp only [H,AM1]
   rw [<-jp,pow_succ]
   push_cast
   ring
  have K4:H/2=AM1:=by rw [K2];omega
  rw [K4]
  obtain ⟨v,hv⟩:=h
  obtain ⟨u,hu⟩:=Ab2
  rw [K2] at hv hu
  apply Int.dvd_iff_emod_eq_zero.mp
  refine ⟨v-2*u,?_⟩
  have heq:2*(n.tE-(2*n.Xq+n.RE)+
    (n.Np-n.W4))=2*(AM1*(v-2*u)):=by
   linear_combination hv -2*hu
  omega
 rw[ai,av]
 have one:=IEf (D:=D) x
 rw[ai] at one
 have BtH:0<=uem D x:=by unfold uem;split<;>decide
 have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.Kw input.ADn x
 rw[ai,av] at hs
 have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.Kw input.ADn x AGx 1 1 pr
 have AOE:=data.utH input.p2 input.q2 input.r2 1 1 x AGx pr input.bn input.qn direct
 rw[map_one,map_one,ord_one] at AOE
 have pl:=IlF pr hs AOE
 have O1:n.Np=0\/H<=n.Np:=by
  rcases hg.2.2.2.2.2.1 with h | h
  .exact .inl (le_antisymm h pr.Awx)
  .exact .inr h
 have K3:32<=H:=by
  have h:32<=(2^j:ℕ):=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) ZU
  dsimp only [H]
  exact_mod_cast h
 refine O5Q pl BtH one K3 O1 pr.Awx
   (Int.dvd_iff_emod_eq_zero.mp AQT) hc km pr.uiX ?_ ?_ ?_
 .have ACX:=pr.A1b
  have AM1:=pr.AmH
  have BNz:=pr.Zd
  omega
 .have ACX:=pr.A1c
  have AM1:=pr.Avg
  have BNz:=pr.A0I
  omega
 have ACX:=pr.A7M
 have AM1:=pr.Zd
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
