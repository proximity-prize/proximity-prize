import ProximityPrize.SubmissionBinaryLower.BetaKOne42
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open ubQ
open scoped Classical BigOperators
structure TFk where
 order:ℤ
 BFw:ℤ
 leading:ℤ
 middle:ℤ
def S1Y (j:Fin 5) (a H ρ m:ℤ):Prop:=
 match j.val with
 | 0=>a=2/\H=2/\ρ=0/\m=4
 | 1=>a=1/\H=1/\ρ=1/\m=3
 | 2=>a=0/\H=0/\ρ=2/\m=2
 | 3=>a=4/\H=0/\ρ=0/\m=4
 | _=>6<=a+H+2*ρ
section Native
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY
open ucB
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "emb" => algebraMap Fld L
local notation "I" => BinaryIRSProfile.Index
structure CCg (D:Mt) (p q r:Fld[X]):Prop where
 middle:D.gj 1≠0
 Brd:q≠0
 C6X:p^2=(D.gj 2*D.gj 0).derivative
 CRX:q^2=(D.gj 2*D.gj 1).derivative
 Cin:r^2=(D.gj 1*D.gj 0).derivative
abbrev Bx0 (x:L):=
 ∀ i:BinaryIRSProfile.Index,emb (BinaryIRSProfile.domain i)≠x
noncomputable def Ayt (D:Mt) (x:L):ℤ:=
 ((D.gj 2).map emb).rootMultiplicity x
noncomputable def u2P (D:Mt) (x:L):ℤ:=
 ((D.gj 1).map emb).rootMultiplicity x
noncomputable def BfX {D:Mt} {S:Ra D} {p q r:Fld[X]}
  (data:A0x S p q r) (x:L):ℤ:=ord x (extend emb data.R)
structure TFg {D:Mt} {S:Ra D} {p q r:Fld[X]}
  (data:A0x S p q r) (ON:Finset L) where
 tag:L->Fin 5
 Qw:L->ℤ
 AGy:∀ x∈ON,S1Y (tag x) (Ayt D x) (u2P D x)
  (BfX data x) (Qw x)
noncomputable def FlF (D:Mt) (i:I):ℤ:=
 ord (BinaryIRSProfile.domain i) (KT (D.gj 1)/KT LY)
end Native
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial ubl ubQ ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def FlG {D:Mt} {S:Ra D} {p q r:Fld[X]}
  (data:A0x S p q r) (i:I):ℤ:=
 ord (BinaryIRSProfile.domain i) data.R
noncomputable def EGW (D:Mt) (i:I):ℤ:=
 (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)
noncomputable def GWu {D:Mt} {S:Ra D} {p q r:Fld[X]}
  (data:A0x S p q r) (i:I):ℤ:=
 data.d.rootMultiplicity (BinaryIRSProfile.domain i)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial ubQ ubY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure TFi where
 MW:ℤ
 count:ℤ
 leading:ℤ
 middle:ℤ
 Ojo:ℤ
 BfX:ℤ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubY ubQ ucB
open scoped Classical BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2500000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "emb" => algebraMap Fld L
def SCr (c:Fin 3) (a H rho MW m:ℤ):Prop:=
 match c.val with
 | 0=>2*MW<=m+rho
 | 1=>8*MW+H<=2*m+4*rho+a
 | _=>8*MW<=4*rho+a
noncomputable def AlO {D:Mt} {S:Ra D} {p q r:Fld[X]}
  (data:A0x S p q r) (x:L):ℤ:=
 (data.d.map emb).rootMultiplicity x
structure TFb {D:Mt} {S:Ra D} {p q r:Fld[X]}
  (data:A0x S p q r) (ON:Finset L) where
 tag:L->Fin 3
 m:L->ℤ
 positive:∀ x∈ON,0<AlO data x
 shape:∀ x∈ON,
  let a:=Ayt D x
  let H:=u2P D x
  let r:=BfX data x
  let t:=AlO data x
  0<=a/\0<=H/\0<=m x/\0<=a+2*r/\m x<=2*(a+2*r)/\5*m x<=a+H+8*t/\
   SCr (tag x) a H r t (m x)
structure TFd where
 MW:ℤ
 count:ℤ
 leading:ℤ
 middle:ℤ
 Ojo:ℤ
 BfX:ℤ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.Mt
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 2200000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial ubl ubY ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 3200000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L
variable {D:Mt} {S:Ra D} {p q r:Fld[X]}
noncomputable def Cw0 (data:A0x S p q r):Finset L:=
 (data.d.map j).roots.toFinset
theorem ICg (data:A0x S p q r) (x:L):
  x∈Cw0 data↔0<AlO data x:=by
 have ne:=(Polynomial.map_ne_zero_iff (j).injective).mpr data.By2
 unfold Cw0 AlO
 rw[Multiset.mem_toFinset,mem_roots ne,<-rootMultiplicity_pos ne]
 exact_mod_cast (Iff.rfl:(0<(data.d.map j).rootMultiplicity x)↔_)
theorem FW1 (data:A0x S p q r) (i:I):
  AlO data (uh4 i)=GWu data i:=by
 unfold AlO GWu
 rw[show uh4 i=j (BinaryIRSProfile.domain i) from rfl]
 rw[<-eq_rootMultiplicity_map (j).injective]
theorem HDL (data:A0x S p q r) (i:I):
  BfX data (uh4 i)=FlG data i:=by
 exact Ccf j _ _ data.A3X
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial ubQ ubY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2600000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L
variable {D:Mt} {S:Ra D} {p q r:Fld[X]}
structure TFj where
 count:ℤ
 leading:ℤ
 middle:ℤ
 Qw:ℤ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial ubl ubY ubQ ucB
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3300000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L
local notation "J" => algebraMap L[X] (FractionRing L[X])
variable {D:Mt} {S:Ra D} {p q r:Fld[X]}
noncomputable def u90 (data:A0x S p q r):ℤ:=
 Mb (ABB (udN D)/(KT data.e)^4)
noncomputable def Ccb (D:Mt) (x:L):ℤ:=
 ord x (J ((D.gj 1).map j)/J (LY.map j))
noncomputable def BFw (data:A0x S p q r) (x:L):ℤ:=
 (data.source.map j).rootMultiplicity x
theorem M5e (data:A0x S p q r):
  ∑ x∈Cw0 data,AlO data x=(data.d.natDegree:ℤ):=by
 have h:=(SSM data).2.2.2
 simp only[AlO,<-Nat.cast_sum,Cw0,h]
end
section
open ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3300000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
local notation "J" => algebraMap L[X] (FractionRing L[X])
variable {D:Mt} {S:Ra D} {p q r:Fld[X]}
theorem GBa (D:Mt) (i:I):
  Ayt D (uh4 i)=EGW D i:=by
 unfold Ayt EGW
 change (((D.gj 2).map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)=_
 rw[<-eq_rootMultiplicity_map (jK).injective]
theorem HDK (D:Mt) (bn:D.gj 1≠0) (i:I):
  Ccb D (uh4 i)=FlF D i:=by
 have Mn:LY≠0:=fun z=>by have e:=udu;rw[z,natDegree_zero] at e;omega
 have mapNe (t:Fld[X]) (tn:t≠0):KT t≠0:=by
  intro z
  exact tn ((IsFractionRing.injective Fld[X] (FractionRing Fld[X])) (by simpa using z))
 have h:=div_ne_zero (mapNe _ bn) (mapNe _ Mn)
 unfold Ccb FlF
 change ord (jK (BinaryIRSProfile.domain i)) (J ((D.gj 1).map jK)/J (LY.map jK))=_
 rw[<-BJl jK (D.gj 1),<-BJl jK LY,<-map_div₀]
 exact Ccf jK _ _ h
theorem HDB (D:Mt) (bn:D.gj 1≠0) (x:L) (out:Bx0 x):
  Ccb D x=u2P D x:=by
 have unit:=u0m x out
 have mn:LY.map jK≠0:=fun z=>unit (by rw[z,eval_zero])
 have bn':=(Polynomial.map_ne_zero_iff (jK).injective).mpr bn
 unfold Ccb u2P
 rw[uo4 _ bn' mn,rootMultiplicity_eq_zero unit,Nat.cast_zero,sub_zero]
end
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY u1R ubY.Ra
open uAQT ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
theorem SSN {D:Mt} {S:Ra D}
  {p q r:K[X]} (data:A0x S p q r) (p0:S.P0=0) (m21:S.M21≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let Xo:=GAB S p0 m21
  q.natDegree+2*S.D2.natDegree=
   5*((S.p.comp (X^2)).natDegree/2)+Xo.K1.natDegree+Xo.AlU.natDegree/\
  Mb data.AUp+2097152=
   ((S.p.comp (X^2)).natDegree/2:ℕ)+Xo.AlU.natDegree+Xo.M0s.natDegree:=by
 let Xo:=GAB S p0 m21
 refine ⟨SRu Xo q qn q2,?_⟩
 have d:=data.uBkw p2 q2 r2
 have f:=congrArg natDegree Xo.GWV
 rw[natDegree_pow,natDegree_mul Xo.EqS Xo.HW9] at f
 have δ:=ujX S.p
 change Mb data.AUp+2097152=
  ((S.p.comp (X^2)).natDegree/2:ℕ)+Xo.AlU.natDegree+Xo.M0s.natDegree
 omega
end
section
open Polynomial ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
theorem SSI {D:Mt} {S:Ra D}
  {p q r:K[X]} (data:A0x S p q r):
  let f:=algebraMap K (AlgebraicClosure K)
  ∃ j:ℕ,∃ APg AeD:K[X],j<=18/\APg≠0/\AeD≠0/\IsCoprime APg AeD/\
   data.d=APg^(2^j)/\data.e=AeD^(2^j)/\(APg*AeD).derivative≠0/\
   (APg*AeD).derivative.natDegree<=AeD.natDegree+data.source.natDegree/(2^(j+3))/\
   APg.natDegree<=(data.d.map f).roots.toFinset.card+(APg*AeD).derivative.natDegree/\
   ∀ x:AlgebraicClosure K,((data.d.map f).rootMultiplicity x)=2^j*((APg.map f).rootMultiplicity x):=by
 dsimp only
 let Level (j:ℕ):Prop:=∃ d e:K[X],data.d=d^(2^j)/\data.e=e^(2^j)
 have K4:Level 0:=⟨data.d,data.e,by simp⟩
 have bound (j:ℕ) (h:Level j):j<=18:=by
  obtain ⟨d,e,df,ef⟩:=h
  have eq:=data.GUU
  rw[df,ef,natDegree_pow,natDegree_pow] at eq
  have AdM:2^j∣(2^j)*d.natDegree:=dvd_mul_right _ _
  have Af5:2^j∣(2^j)*e.natDegree:=dvd_mul_right _ _
  have out:=Nat.dvd_sub AdM Af5
  rw[show (2:ℕ)^j*d.natDegree-(2:ℕ)^j*e.natDegree=262144 by omega] at out
  have le:(2:ℕ)^j<=2^18:=Nat.le_of_dvd (by decide:0<262144) out
  by_contra! BN9
  exact (not_le_of_gt (pow_lt_pow_right₀ (by decide:(1:ℕ)<2) BN9)) le
 let j:=Nat.findGreatest Level 18
 have jh:j<=18:=Nat.findGreatest_le _
 obtain ⟨APg,AeD,df,ef⟩:Level j:=Nat.findGreatest_spec (by decide:0<=18) K4
 have pos:0<(2:ℕ)^j:=by positivity
 have dn:APg≠0:=fun z=>data.By2 (by rw[df,z,zero_pow (Nat.ne_of_gt pos)])
 have en:AeD≠0:=fun z=>data.Csv (by rw[ef,z,zero_pow (Nat.ne_of_gt pos)])
 have dD:APg∣data.d:=by rw[df];simpa only [pow_one] using (pow_dvd_pow APg pos)
 have eD:AeD∣data.e:=by rw[ef];simpa only [pow_one] using (pow_dvd_pow AeD pos)
 have WU:=(data.coprime.of_isCoprime_of_dvd_left dD).of_isCoprime_of_dvd_right eD
 have diff:(APg*AeD).derivative≠0:=by
  intro z
  obtain ⟨da,ea⟩:=(Mwq WU).mp z
  obtain ⟨AHl,dR⟩:=(uiP _).mp da
  obtain ⟨AdM,eR⟩:=(uiP _).mp ea
  have next:Level (j+1):=by
   refine ⟨AHl,AdM,?_,?_⟩
   .rw[df,dR,<-pow_mul,pow_succ,Nat.mul_comm 2]
   .rw[ef,eR,<-pow_mul,pow_succ,Nat.mul_comm 2]
  have impossible:j+1<=j:=Nat.le_findGreatest (bound _ next) next
  omega
 have source:data.source=LY*AeD^(2^(j+3))+APg^(2^(j+3)):=by
  rw[data.DD1,df,ef,<-pow_mul,<-pow_mul,pow_add]<;>rfl
 obtain ⟨low,high,lo,hi,linear,split⟩:=usP (j+3) (by omega)
 have Kw:=IAe (j+3) LY low high APg AeD data.source ⟨lo,hi⟩ en linear split source
 let f:=algebraMap K (AlgebraicClosure K)
 have nz (p:K[X]) (pn:p≠0):p.map f≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr pn
 have K2:((APg.map f)*(AeD.map f)).derivative=((APg*AeD).derivative).map f:=by
  rw[<-Polynomial.map_mul,derivative_map]
 have roots:(APg.map f).roots.toFinset=(data.d.map f).roots.toFinset:=by
  ext x
  rw[Multiset.mem_toFinset,Multiset.mem_toFinset,mem_roots (nz _ dn),mem_roots (nz _ data.By2)]
  change (APg.map f).eval x=0↔(data.d.map f).eval x=0
  rw[df,Polynomial.map_pow,eval_pow]
  constructor
  .intro z
   rw[z,zero_pow (Nat.ne_of_gt pos)]
  .intro z
   by_contra h
   exact pow_ne_zero _ h z
 have budget:=RjL (APg.map f) (AeD.map f) (nz _ dn) (nz _ en)
  (by rw[K2];exact nz _ diff)
 rw[K2,roots,natDegree_map_eq_of_injective f.injective,natDegree_map_eq_of_injective f.injective] at budget
 refine ⟨j,APg,AeD,jh,dn,en,WU,df,ef,diff,Kw,budget,?_⟩
 intro x
 change ((data.d.map f).rootMultiplicity x)=2^j*((APg.map f).rootMultiplicity x)
 rw[df,Polynomial.map_pow]
 generalize 2^j=n
 induction n with
 | zero=>rw[pow_zero,<-map_one (C:AlgebraicClosure K→+*(AlgebraicClosure K)[X]),rootMultiplicity_C,zero_mul]
 | succ i ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero i (nz _ dn)) (nz _ dn)),ih,Nat.succ_mul]
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial ubQ ubY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 2700000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "jK" => algebraMap Fld L
variable {D:Mt} {S:Ra D} {p q r:Fld[X]}
structure BJm (data:A0x S p q r) where
 j:ℕ
 d0:Fld[X]
 e0:Fld[X]
 OV9:j<=18
 Ic5:d0≠0
 GTY:e0≠0
 reduced:IsCoprime d0 e0
 Dmn:data.d=d0^(2^j)
 Px:data.e=e0^(2^j)
 LEC:(d0*e0).derivative≠0
 IZ8:(d0*e0).derivative.natDegree<=e0.natDegree+data.source.natDegree/(2^(j+3))
 OY6:d0.natDegree<=(Cw0 data).card+(d0*e0).derivative.natDegree
 multiplicity:∀ x:L,(data.d.map jK).rootMultiplicity x=2^j*((d0.map jK).rootMultiplicity x)
theorem SS3 (data:A0x S p q r):Nonempty (BJm data):=by
 obtain ⟨j,d0,e0,bound,dn,en,red,ds,es,df,Kw,rc,rm⟩:=SSI data
 exact ⟨⟨j,d0,e0,bound,dn,en,red,ds,es,df,Kw,rc,rm⟩⟩
namespace BJm
variable {data:A0x S p q r} (F:BJm data)
def order:ℕ:=2^F.j
theorem EqC:0<F.order:=by unfold order;positivity
theorem IcO (x:L):
  AlO data x=(F.order:ℤ)*((F.d0.map jK).rootMultiplicity x:ℤ):=by
 have e:=F.multiplicity x
 unfold AlO order
 exact_mod_cast e
theorem u45 (x:L):(F.order:ℤ)∣AlO data x:=
 ⟨(F.d0.map jK).rootMultiplicity x,F.IcO x⟩
theorem Sjz:
  (∑ x∈Cw0 data,((AlO data x:ℚ)/(F.order:ℚ)-1))=
   (F.d0.natDegree:ℚ)-(Cw0 data).card:=by
 have gd:(data.d.natDegree:ℤ)=(F.order:ℤ)*F.d0.natDegree:=by
  have df:=F.Dmn
  rw[df,natDegree_pow]
  simp only[order,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 have g:=congrArg (fun n:ℤ=>(n:ℚ)) (M5e data)
 have K3:=congrArg (fun n:ℤ=>(n:ℚ)) gd
 push_cast at g K3
 have no:(F.order:ℚ)≠0:=by exact_mod_cast Nat.ne_of_gt F.EqC
 rw[Finset.sum_sub_distrib,<-Finset.sum_div,Finset.sum_const,nsmul_eq_mul,mul_one,g,K3]
 field_simp
theorem RtY:
  (∑ x∈Cw0 data,((AlO data x:ℚ)/(F.order:ℚ)-1))<=
   (data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ)):=by
 rw[F.Sjz]
 have Kw:=F.IZ8
 have deg:=F.OY6
 have K5:((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)<=
   (data.source.natDegree:ℚ)/(8*(F.order:ℚ)):=by
  have hp:(0:ℚ)<(F.order:ℚ):=by exact_mod_cast F.EqC
  have op:(0:ℚ)<8*(F.order:ℚ):=mul_pos (by norm_num) hp
  apply (le_div_iff₀ op).2
  have w:=Nat.div_mul_le_self data.source.natDegree (2^(F.j+3))
  have f:(2^(F.j+3):ℕ)=8*F.order:=by unfold order;rw[pow_add];ring
  have fQ:((2^(F.j+3):ℕ):ℚ)=8*(F.order:ℚ):=by exact_mod_cast f
  have wQ:((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)*
    ((2^(F.j+3):ℕ):ℚ)<=data.source.natDegree:=by exact_mod_cast w
  simpa only [fQ] using wQ
 have K6:data.e.natDegree=F.order*F.e0.natDegree:=by
  rw[F.Px,natDegree_pow,order]
 have eQ:(data.e.natDegree:ℚ)/(F.order:ℚ)=F.e0.natDegree:=by
  rw[K6,Nat.cast_mul]
  field_simp[show (F.order:ℚ)≠0 by exact_mod_cast Nat.ne_of_gt F.EqC]
 have dQ:(F.d0.natDegree:ℚ)<=(Cw0 data).card+(F.d0*F.e0).derivative.natDegree:=by exact_mod_cast deg
 have cQ:((F.d0*F.e0).derivative.natDegree:ℚ)<=F.e0.natDegree+
   ((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ):=by exact_mod_cast Kw
 linarith only[K5,eQ,dQ,cQ]
end BJm
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ubl ubY ubY.Mt u1R
open ubQ ucB ucP udk
open ujA uby
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L
section
def u6J (k:ℕ):ℤ:=
 if k=0 then 13 else if k=1 then 8 else if k=3 then -10 else 0
def BIk (a ρ τ:ℤ):ℤ:=8*a+20*ρ-8*τ
def DZa (k:ℕ) (a ρ τ:ℤ):ℤ:=BIk a ρ τ+u6J k
end
section
theorem STZ {k:ℕ} {a H ρ τ y θ γ m:ℤ}
  (B:CGy k a H ρ τ y θ γ m):
  (τ=0/\a<=BIk a ρ τ+uqe k) \/
  (0<τ/\(a<=BIk a ρ τ\/4*a<=BIk a ρ τ+4*H+16-4*uhx k)):=by
 have ha:=B.CcT
 have ht:=B.FC5
 have hh:=B.Avg
 unfold BIk
 by_cases z:τ=0
 .have off:=B.EpU z
  left;refine ⟨z,?_⟩
  unfold uqe at*
  split_ifs at*<;>omega
 have hm:=B.CWK
 have hw:=B.Bow
 have hy:y=1:=B.CWO.trans (ite_eq_left (by omega))
 have alt:=B.third_term_alternative
 unfold ufX uhx at*
 split_ifs at*<;>omega
theorem Jmu {a H ρ τ y θ γ m:ℤ} (B:DOz a H ρ τ y θ γ m):
  a<=BIk a ρ τ+3*y\/4*a<=BIk a ρ τ+4*H:=by
 have hh:=B.FCu
 have ha:=B.CcT
 have ht:=B.HRX
 have hy:=B.CWO
 have hw:=B.Bow
 have hc:=B.CWK
 unfold BIk
 rcases B.EGA with h|h|h<;>omega
theorem JpA {a H ρ τ y θ γ m:ℤ}
  (B:CGy 2 a H ρ τ y θ γ m)
  (AJO:BIk a ρ τ=0) (pos:0<τ):
  a+1<=H/\m<=2*τ-ρ-1:=by
 have ha:=B.CcT
 have Drq:=B.Fkp (by decide)
 have hc:=B.CWK
 have hw:=B.Bow
 have hd:=B.DY5
 have hp:=B.DPJ
 have AVb:=B.third_term_alternative
 have hy:y=1:=B.CWO.trans (ite_eq_left pos)
 norm_num[ufX,uhx] at hc hp AVb
 unfold BIk at AJO
 rcases AVb with h|h|h<;>omega
theorem SNe {a H ρ τ y θ γ m:ℤ}
  (B:CGy 1 a H ρ τ y θ γ m) (AJO:BIk a ρ τ= -8):
  0<τ/\m<=2*τ-ρ-1:=by
 have ha:=B.CcT
 have ht:=B.FC5
 have hγ:=B.DY5
 have hp:=B.DPJ
 have ho:=B.EpU
 norm_num[ufX,uqe] at hp ho
 unfold BIk at AJO
 by_cases z:τ=0
 .have:=ho z (by omega)
  omega
 omega
theorem SBw {a H ρ τ y θ γ m:ℤ}
  (B:DOz a H ρ τ y θ γ m) (AJO:BIk a ρ τ=0)
  (pos:0<τ):a<=H/\(8∣τ->a%2=1->23<=a):=by
 have ha:=B.CcT
 have Drq:=B.FCu
 have hc:=B.CWK
 have hw:=B.Bow
 have hd:=B.DY5
 have hp:=B.DPJ
 have hy:=B.Dyt pos
 unfold BIk at AJO
 have hm:2*τ-ρ<=m:=by rcases B.EGA with h|h|h<;>omega
 have par:=B.FDA
 by_cases h:a<m
 .have:=par h
  omega
 omega
theorem SfR {a H ρ τ y θ γ m:ℤ} (B:CGy 2 a H ρ τ y θ γ m)
  (AJO:BIk a ρ τ=0) (nt:¬ 0<τ):a=0:=by
 have ha:=B.CcT
 have ht:=B.FC5
 have hp:=B.EpU
 norm_num[uqe] at hp
 unfold BIk at AJO
 by_contra n
 have h:=hp (by omega) (by omega)
 omega
theorem SDq {a H ρ τ y θ γ m:ℤ}
  (B:CGy 1 a H ρ τ y θ γ m) (AJO:BIk a ρ τ= -4):
  (τ=0→a=7->5<=H)/\(τ=4→a=1->1<=H):=by
 have wr:=B.Bow
 have hc:=B.CWK
 have hm:=B.third_term_alternative
 have hy:=B.CWO
 have hh:=B.Avg
 have lp:=B.FDA
 have mp:=B.LFR
 norm_num[ufX,uhx] at hc hm
 unfold BIk at AJO
 constructor<;>intro t a0<;>split_ifs at hy<;>omega
theorem SBv {a H ρ τ y θ γ m:ℤ}
  (B:DOz a H ρ τ y θ γ m) (AJO:BIk a ρ τ=0)
  (pos:0<τ) (odd:a%2=1):8*τ<=3*a/\a<=H:=by
 have ha:=B.CcT
 have Drq:=B.FCu
 have hc:=B.CWK
 have hw:=B.Bow
 have hd:=B.DY5
 have hp:=B.DPJ
 have hy:=B.Dyt pos
 unfold BIk at AJO
 have hm:2*τ-ρ<=m:=by rcases B.EGA with h|h|h<;>omega
 by_cases h:a<m
 .have:=B.FDA h
  omega
 omega
end
end ProximityPrize.SubmissionBinaryLower.ufn
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
section
open Polynomial ubQ ubY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
variable {D:Mt} {S:Ra D} {p q r:Fld[X]}
end
section
open Polynomial ubl ubQ ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 650000
set_option maxRecDepth 5400
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
variable {D:Mt} {s:Ra D} {p q r:Fld[X]}
open scoped Classical
theorem SSu (data:A0x s p q r)
  (G:CCg D p q r) (i:I) (h:D.k i=3)
  (ADn:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  EGW D i=1/\0<FlG data i:=by
 obtain ⟨gamma,g4,form⟩:=data.FEN
 have gn:gamma≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
 have ge:KT (C gamma)≠0:=fun z=>C_ne_zero.mpr gn
  (IsFractionRing.injective Fld[X] E (by simpa [KT] using z))
 have e:=RjM i h ADn G.middle p q r data.AUp
  (KT (C gamma)*data.R) data.B40 (mul_ne_zero ge data.A3X)
  G.C6X G.CRX G.Cin data.oA form
 obtain ⟨a,_,rho⟩:=e
 change 0<ord (BinaryIRSProfile.domain i) (KT (C gamma)*data.R) at rho
 rw[Tp _ ge data.A3X,AKm,rootMultiplicity_C,Nat.cast_zero,zero_add] at rho
 rw[AKm] at a
 exact ⟨a,rho⟩
end
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ubl ubY ubY.Mt u1R
open ubQ ucB ucP udk
open ujA uby
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L
attribute [local irreducible] LY
theorem IEO {D:Mt} {S:Ra D} {p q r:Fld[X]}
  (data:A0x S p q r) (G:CCg D p q r):
  ((D.gj 2).natDegree:ℤ)+4*Mb data.R<=(D.Mg:ℤ)-5242874-4 \/
  3*((D.gj 2).natDegree:ℤ)+8*Mb data.R+data.source.natDegree-
   8*(data.e.natDegree:ℤ)<=3*((D.Mg:ℤ)-5242874)-8:=by
 have nz (P:Fld[X]) (hn:P≠0):KT P≠0:=
  fun z=>hn ((IsFractionRing.injective Fld[X] E) (by simpa using z))
 have an:=nz _ D.ucc
 have bn:=nz _ G.middle
 have Mn:KT LY≠0:=nz _ (fun h=>by have hm:=udu;rw[h,natDegree_zero] at hm;omega)
 have ys:=data.FkQ
 have Yn:KT data.source≠0:=nz _ (fun h=>by rw[h,natDegree_zero] at ys;omega)
 have dn:=nz _ data.By2
 have de:=data.GUU
 let J:=KT (D.gj 2)*(KT LY)^3*KT data.source*data.R^4/(KT data.d)^8
 have LG:=mul_ne_zero an (pow_ne_zero 3 Mn)
 have AyX:=mul_ne_zero LG Yn
 have Lc:=mul_ne_zero AyX (pow_ne_zero 4 data.A3X)
 have Jn:J≠0:=div_ne_zero Lc (pow_ne_zero 8 dn)
 have jd:Mb J=((D.gj 2).natDegree:ℤ)+4194304+data.source.natDegree+
   4*Mb data.R-8*data.e.natDegree:=by
  unfold J
  rw[ufz Lc (pow_ne_zero 8 dn),uc8 AyX (pow_ne_zero 4 data.A3X),
   uc8 LG Yn,uc8 an (pow_ne_zero 3 Mn),udA Mn,
   udA data.A3X,udA dn,AAJ,AAJ,
   AAJ,AAJ,udu]
  push_cast
  omega
 have hB:=D.uh3 1
 have hC:=D.uh3 0
 have wf:=D.ARc
 norm_num[wY] at hB hC wf
 let T:=KT (D.gj 2)*(iV S)^4+KT (D.gj 1)*(iV S)^2
 have Uu:J=T+KT (D.gj 0):=by
  change J=T+_
  rw[data.FkS]
  change J=T+(T+J)
  rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have bound:=ukm (Uu ▸ Jn)
 rw[<-Uu,AAJ] at bound
 rcases le_max_iff.mp bound with hT | hc
 .by_cases Tz:T=0
  .rw[Tz,zero_add] at Uu
   have h:=congrArg Mb Uu
   rw[AAJ] at h
   left;omega
  have vn:iV S≠0:=by
   intro h
   apply Tz
   simp[T,h]
  have hn:=ukm Tz
  rw[uc8 an (pow_ne_zero 4 vn),uc8 bn (pow_ne_zero 2 vn),
   udA vn,udA vn,AAJ,AAJ] at hn
  have hq:=data.IZa
  have hc:=data.degree_coefficient_source G.middle
  have hr:=congrArg Mb data.BIi
  rw[uc8 (nz _ G.Brd) (pow_ne_zero 2 vn),udA vn,
   AAJ,AAJ] at hr
  have hd:=natDegree_derivative_le (D.gj 1*D.gj 0)
  rw[<-G.Cin,natDegree_pow] at hd
  have K7:=hd.trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  norm_num only [Nat.cast_ofNat] at hn hr
  rcases le_max_iff.mp (hT.trans hn) with leftA | rightB
  .left;omega
  .right;omega
 .left;omega
