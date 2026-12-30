import ProximityPrize.SubmissionBinaryLower.BetaKOne42
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open ubQ
open scoped Classical BigOperators
structure ExteriorPole where
 order:ℤ
 sourceOrder:ℤ
 leading:ℤ
 middle:ℤ
def uDh2 (j:Fin 5)(a H ρ m:ℤ):Prop:=
 match j.val with
 | 0=> a=2/\H=2/\ρ=0/\m=4
 | 1=> a=1/\H=1/\ρ=1/\m=3
 | 2=> a=0/\H=0/\ρ=2/\m=2
 | 3=> a=4/\H=0/\ρ=0/\m=4
 | _=> 6<= a+H+2*ρ
section Native
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY
open ucB
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "emb" => algebraMap Fld L
local notation "I" => BinaryIRSProfile.Index
structure PlaceInputs (D:ubN)(p q r:Fld[X]):Prop where
 middle:D.gj 1≠0
 qNonzero:q≠0
 pSquare:p^2=(D.gj 2*D.gj 0).derivative
 qSquare:q^2=(D.gj 2*D.gj 1).derivative
 rSquare:r^2=(D.gj 1*D.gj 0).derivative
abbrev Outside (x:L):=
 ∀ i:BinaryIRSProfile.Index,emb (BinaryIRSProfile.domain i)≠x
noncomputable def leadingOrder (D:ubN)(x:L):ℤ:=
 ((D.gj 2).map emb).rootMultiplicity x
noncomputable def u2P (D:ubN)(x:L):ℤ:=
 ((D.gj 1).map emb).rootMultiplicity x
noncomputable def ROrder {D:ubN} {S:ubh D} {p q r:Fld[X]}(data:NativeFlatBetaData S p q r)(x:L):ℤ:=ord x (extend emb data.R)
structure TauTwoAssignment {D:ubN} {S:ubh D} {p q r:Fld[X]}(data:NativeFlatBetaData S p q r)(sites:Finset L) where
 tag:L->Fin 5
 pole:L->ℤ
 fits: ∀ x∈sites,uDh2 (tag x) (leadingOrder D x) (u2P D x)
  (ROrder data x) (pole x)
noncomputable def nodeMiddle (D:ubN)(i:I):ℤ:=
 ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom)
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
noncomputable def nodeROrder {D:ubN} {S:ubh D} {p q r:Fld[X]}(data:NativeFlatBetaData S p q r)(i:I):ℤ:=
 ord (BinaryIRSProfile.domain i) data.R
noncomputable def nodeLeading (D:ubN)(i:I):ℤ:=
 (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)
noncomputable def nodeTau {D:ubN} {S:ubh D} {p q r:Fld[X]}(data:NativeFlatBetaData S p q r)(i:I):ℤ:=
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
structure NodeRootTotals where
 tau:ℤ
 count:ℤ
 leading:ℤ
 middle:ℤ
 planePole:ℤ
 ROrder:ℤ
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
def uCCE (c:Fin 3)(a H b tau m:ℤ):Prop:=
 match c.val with
 | 0=> 2*tau<= m+b
 | 1=> 8*tau+H<=2*m+4*b+a
 | _=> 8*tau<=4*b+a
noncomputable def tauOrder {D:ubN} {S:ubh D} {p q r:Fld[X]}(data:NativeFlatBetaData S p q r)(x:L):ℤ:=
 (data.d.map emb).rootMultiplicity x
structure ExteriorRootAssignment {D:ubN} {S:ubh D} {p q r:Fld[X]}(data:NativeFlatBetaData S p q r)(sites:Finset L) where
 tag:L->Fin 3
 m:L->ℤ
 positive: ∀ x∈sites,0< tauOrder data x
 shape: ∀ x∈sites,
  let a:=leadingOrder D x;let H:=u2P D x;let r:=ROrder data x;let t:=tauOrder data x
  0<= a/\0<= H/\0<= m x/\0<= a+2*r/\m x<=2*(a+2*r)/\5*m x<= a+H+8*t /\
   uCCE (tag x) a H r t (m x)
structure ExteriorRootTotals where
 tau:ℤ
 count:ℤ
 leading:ℤ
 middle:ℤ
 planePole:ℤ
 ROrder:ℤ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.ubN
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
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
noncomputable def betaRoots (data:NativeFlatBetaData S p q r):Finset L:=
 (data.d.map j).roots.toFinset
lemma uAVT (data:NativeFlatBetaData S p q r)(x:L):
  x∈betaRoots data↔0< tauOrder data x:=by
 have a:=(Polynomial.map_ne_zero_iff (j).injective).mpr data.d_ne;unfold betaRoots tauOrder;rw[Multiset.mem_toFinset,mem_roots a,<-rootMultiplicity_pos a];exact_mod_cast (Iff.rfl:(0<(data.d.map j).rootMultiplicity x)↔_)
lemma uAGs (data:NativeFlatBetaData S p q r)(i:I):
  tauOrder data (uh4 i)=nodeTau data i:=by
 unfold tauOrder nodeTau;rw[show uh4 i=j (BinaryIRSProfile.domain i) from rfl];rw[<-eq_rootMultiplicity_map (j).injective]
lemma uAi3 (data:NativeFlatBetaData S p q r)(i:I):
  ROrder data (uh4 i)=nodeROrder data i:=by
 exact ord_extend j _ _ data.R_ne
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
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
structure BigPoleTotals where
 count:ℤ
 leading:ℤ
 middle:ℤ
 pole:ℤ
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
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
noncomputable def u90 (data:NativeFlatBetaData S p q r):ℤ:=
 spatialDegree (rationalOdd (udN D)/(planeMap data.e)^4)
noncomputable def middleOrder (D:ubN)(x:L):ℤ:=
 ord x (J ((D.gj 1).map j)/J (Ndom.map j))
noncomputable def sourceOrder (data:NativeFlatBetaData S p q r)(x:L):ℤ:=
 (data.source.map j).rootMultiplicity x
lemma uBO6 (data:NativeFlatBetaData S p q r):
  ∑ x∈betaRoots data,tauOrder data x=(data.d.natDegree:ℤ):=by
 have h:=(uCZp data).2.2.2;simp only[tauOrder,<-Nat.cast_sum,betaRoots,h]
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
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
lemma uAVl (D:ubN)(i:I):
  leadingOrder D (uh4 i)=nodeLeading D i:=by
 unfold leadingOrder nodeLeading;change (((D.gj 2).map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)=_;rw[<-eq_rootMultiplicity_map (jK).injective]
lemma uAi2 (D:ubN)(c:D.gj 1≠0)(i:I):
  middleOrder D (uh4 i)=nodeMiddle D i:=by
 have b:Ndom≠0:=fun z=> by have e:=udu;rw[z,natDegree_zero] at e;omega
 have a (t:Fld[X]) (tn:t≠0):planeMap t≠0:=by
  intro z;exact tn ((IsFractionRing.injective Fld[X] (FractionRing Fld[X])) (by simpa using z))
 have h:=div_ne_zero (a _ c) (a _ b);unfold middleOrder nodeMiddle;change ord (jK (BinaryIRSProfile.domain i)) (J ((D.gj 1).map jK)/J (Ndom.map jK))=_;rw[<-extend_algebraMap jK (D.gj 1),<-extend_algebraMap jK Ndom,<-map_div₀];exact ord_extend jK _ _ h
lemma uAeI (D:ubN)(c:D.gj 1≠0)(x:L)(b:Outside x):
  middleOrder D x=u2P D x:=by
 have unit:=u0m x b;have d:Ndom.map jK≠0:=fun z=> unit (by rw[z,eval_zero])
 have a:=(Polynomial.map_ne_zero_iff (jK).injective).mpr c;unfold middleOrder u2P;rw[uo4 _ a d,rootMultiplicity_eq_zero unit,Nat.cast_zero,sub_zero]
end
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY u1R ubY.ubh
open uAQT ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
lemma uCZq {D:ubN} {S:ubh D}
  {p q r:K[X]}(data:NativeFlatBetaData S p q r)(p0:S.P0=0)(b:S.M21≠0)(e:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(c:q^2=(D.gj 2*D.gj 1).derivative)(g:r^2=(D.gj 1*D.gj 0).derivative):
  let a:=uABD S p0 b
  q.natDegree+2*S.D2.natDegree=
   5*((S.p.comp (X^2)).natDegree/2)+a.K1.natDegree+a.Lam1.natDegree /\
  spatialDegree data.rootK+2097152=
   ((S.p.comp (X^2)).natDegree/2:ℕ)+a.Lam1.natDegree+a.M0s.natDegree:=by
 let a:=uABD S p0 b;refine ⟨uCZK a q e c,?_⟩;have d:=data.uBkw p2 c g;have f:=congrArg natDegree a.hQ2_fac;rw[natDegree_pow,natDegree_mul a.hLam1_ne a.hM0s_ne] at f;have δ:=ujX S.p
 change spatialDegree data.rootK+2097152=
  ((S.p.comp (X^2)).natDegree/2:ℕ)+a.Lam1.natDegree+a.M0s.natDegree
 omega
end
section
open Polynomial ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
lemma uCZk {D:ubN} {S:ubh D}
  {p q r:K[X]}(data:NativeFlatBetaData S p q r):
  let f:=algebraMap K (AlgebraicClosure K)
  ∃ j:ℕ,∃ d₀ e₀:K[X],j<=18/\d₀≠0/\e₀≠0/\IsCoprime d₀ e₀ /\
   data.d=d₀^(2^j)/\data.e=e₀^(2^j)/\(d₀*e₀).derivative≠0 /\
   (d₀*e₀).derivative.natDegree<= e₀.natDegree+data.source.natDegree/(2^(j+3)) /\
   d₀.natDegree<=(data.d.map f).roots.toFinset.card+(d₀*e₀).derivative.natDegree /\
   ∀ x:AlgebraicClosure K,((data.d.map f).rootMultiplicity x)=2^j*((d₀.map f).rootMultiplicity x):=by
 dsimp only;let b (j:ℕ):Prop:=∃ d e:K[X],data.d=d^(2^j)/\data.e=e^(2^j);have y:b 0:=⟨data.d,data.e,by simp⟩
 have bound (j:ℕ) (h:b j):j<=18:=by
  obtain ⟨d,e,df,ef⟩:=h;have eq:=data.degree_d;rw[df,ef,natDegree_pow,natDegree_pow] at eq;have k:2^j∣(2^j)*d.natDegree:=dvd_mul_right _ _;have aa:2^j∣(2^j)*e.natDegree:=dvd_mul_right _ _;have w:=Nat.dvd_sub k aa;rw[show (2:ℕ)^j*d.natDegree-(2:ℕ)^j*e.natDegree=262144 by omega] at w
  have le:(2:ℕ)^j<=2^18:=Nat.le_of_dvd (by decide:0<262144) w
  by_contra! late
  exact (not_le_of_gt (pow_lt_pow_right₀ (by decide:(1:ℕ)<2) late)) le
 let j:=Nat.findGreatest b 18;have jh:j<=18:=Nat.findGreatest_le _;obtain ⟨d₀,e₀,df,ef⟩:b j:=Nat.findGreatest_spec (by decide:0<=18) y
 have c:0<(2:ℕ)^j:=by positivity
 have g:d₀≠0:=fun z=> data.d_ne (by rw[df,z,zero_pow (Nat.ne_of_gt c)])
 have l:e₀≠0:=fun z=> data.e_ne (by rw[ef,z,zero_pow (Nat.ne_of_gt c)])
 have dD:d₀∣data.d:=by rw[df];simpa only [pow_one] using (pow_dvd_pow d₀ c)
 have eD:e₀∣data.e:=by rw[ef];simpa only [pow_one] using (pow_dvd_pow e₀ c)
 have v:=(data.coprime.of_isCoprime_of_dvd_left dD).of_isCoprime_of_dvd_right eD
 have s:(d₀*e₀).derivative≠0:=by
  intro z;obtain ⟨da,ea⟩:=(uAtG v).mp z;obtain ⟨d₁,dR⟩:=(uiP _).mp da;obtain ⟨k,eR⟩:=(uiP _).mp ea
  have t:b (j+1):=by
   refine ⟨d₁,k,?_,?_⟩
   .rw[df,dR,<-pow_mul,pow_succ,Nat.mul_comm 2]
   .rw[ef,eR,<-pow_mul,pow_succ,Nat.mul_comm 2]
  have ab:j+1<= j:=Nat.le_findGreatest (bound _ t) t;omega
 have source:data.source=Ndom*e₀^(2^(j+3))+d₀^(2^(j+3)):=by
  rw[data.source_form,df,ef,<-pow_mul,<-pow_mul,pow_add]<;>rfl
 obtain ⟨low,high,lo,hi,linear,split⟩:=usP (j+3) (by omega)
 have cap:=uASE (j+3) Ndom low high d₀ e₀ data.source ⟨lo,hi⟩ l linear split source;let f:=algebraMap K (AlgebraicClosure K);have a (p:K[X]) (pn:p≠0):p.map f≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr pn
 have m:((d₀.map f)*(e₀.map f)).derivative=((d₀*e₀).derivative).map f:=by
  rw[<-Polynomial.map_mul,derivative_map]
 have roots:(d₀.map f).roots.toFinset=(data.d.map f).roots.toFinset:=by
  ext x;rw[Multiset.mem_toFinset,Multiset.mem_toFinset,mem_roots (a _ g),mem_roots (a _ data.d_ne)];change (d₀.map f).eval x=0↔(data.d.map f).eval x=0;rw[df,Polynomial.map_pow,eval_pow];constructor
  .intro z
   rw[z,zero_pow (Nat.ne_of_gt c)]
  .intro z
   by_contra h
   exact pow_ne_zero _ h z
 have o:=uBVC (d₀.map f) (e₀.map f) (a _ g) (a _ l)
  (by rw[m];exact a _ s)
 rw[m,roots,natDegree_map_eq_of_injective f.injective,natDegree_map_eq_of_injective f.injective] at o;refine ⟨j,d₀,e₀,jh,g,l,v,df,ef,s,cap,o,?_⟩;intro x;change ((data.d.map f).rootMultiplicity x)=2^j*((d₀.map f).rootMultiplicity x);rw[df,Polynomial.map_pow]
 generalize 2^j=n
 induction n with
 | zero=> rw[pow_zero,<-map_one (C:AlgebraicClosure K→+*(AlgebraicClosure K)[X]),rootMultiplicity_C,zero_mul]
 | succ i ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero i (a _ g)) (a _ g)),ih,Nat.succ_mul]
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
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
structure NativeRootLevel (data:NativeFlatBetaData S p q r) where
 j:ℕ
 d0:Fld[X]
 e0:Fld[X]
 level_bound:j<=18
 d_nonzero:d0≠0
 e_nonzero:e0≠0
 reduced:IsCoprime d0 e0
 numerator:data.d=d0^(2^j)
 denominator:data.e=e0^(2^j)
 derivative_nonzero:(d0*e0).derivative≠0
 derivative_cap:(d0*e0).derivative.natDegree<= e0.natDegree+data.source.natDegree/(2^(j+3))
 root_budget:d0.natDegree<=(betaRoots data).card+(d0*e0).derivative.natDegree
 multiplicity: ∀ x:L,(data.d.map jK).rootMultiplicity x=2^j*((d0.map jK).rootMultiplicity x)
lemma uCaf (data:NativeFlatBetaData S p q r):Nonempty (NativeRootLevel data):=by
 obtain ⟨j,d0,e0,bound,dn,en,red,ds,es,df,cap,rc,rm⟩:=uCZk data;exact ⟨⟨j,d0,e0,bound,dn,en,red,ds,es,df,cap,rc,rm⟩⟩
namespace NativeRootLevel
variable {data:NativeFlatBetaData S p q r}(F:NativeRootLevel data)
def order:ℕ:=2^F.j
lemma order_pos:0< F.order:=by unfold order;positivity
lemma root_order (x:L):
  tauOrder data x=(F.order:ℤ)*((F.d0.map jK).rootMultiplicity x:ℤ):=by
 have e:=F.multiplicity x;unfold tauOrder order;exact_mod_cast e
lemma u45 (x:L):(F.order:ℤ)∣tauOrder data x:=
 ⟨(F.d0.map jK).rootMultiplicity x,F.root_order x⟩
lemma uDIO:
  (∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1))=
   (F.d0.natDegree:ℚ)-(betaRoots data).card:=by
 have c:(data.d.natDegree:ℤ)=(F.order:ℤ)*F.d0.natDegree:=by
  have b:=F.numerator;rw[b,natDegree_pow];simp only[order,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 have g:=congrArg (fun n:ℤ=>(n:ℚ)) (uBO6 data)
 have a:=congrArg (fun n:ℤ=>(n:ℚ)) c
 push_cast at g a
 have no:(F.order:ℚ)≠0:=by exact_mod_cast Nat.ne_of_gt F.order_pos
 rw[Finset.sum_sub_distrib,<-Finset.sum_div,Finset.sum_const,nsmul_eq_mul,mul_one,g,a];field_simp
lemma uBlF:
  (∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1))<=
   (data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ)):=by
 rw[F.uDIO];have cap:=F.derivative_cap;have deg:=F.root_budget
 have a:((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)<=
   (data.source.natDegree:ℚ)/(8*(F.order:ℚ)):=by
  have i:(0:ℚ)<(F.order:ℚ):=by exact_mod_cast F.order_pos
  have k:(0:ℚ)<8*(F.order:ℚ):=mul_pos (by norm_num) i
  apply (le_div_iff₀ k).2;have w:=Nat.div_mul_le_self data.source.natDegree (2^(F.j+3));have f:(2^(F.j+3):ℕ)=8*F.order:=by unfold order;rw[pow_add];ring
  have h:((2^(F.j+3):ℕ):ℚ)=8*(F.order:ℚ):=by exact_mod_cast f
  have l:((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)*
    ((2^(F.j+3):ℕ):ℚ)<= data.source.natDegree:=by exact_mod_cast w
  simpa only [h] using l
 have b:data.e.natDegree=F.order*F.e0.natDegree:=by
  rw[F.denominator,natDegree_pow,order]
 have g:(data.e.natDegree:ℚ)/(F.order:ℚ)=F.e0.natDegree:=by
  rw[b,Nat.cast_mul];field_simp[show (F.order:ℚ)≠0 by exact_mod_cast Nat.ne_of_gt F.order_pos]
 have d:(F.d0.natDegree:ℚ)<=(betaRoots data).card+(F.d0*F.e0).derivative.natDegree:=by exact_mod_cast deg
 have c:((F.d0*F.e0).derivative.natDegree:ℚ)<= F.e0.natDegree+
   ((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ):=by exact_mod_cast cap
 linarith only[a,g,d,c]
end NativeRootLevel
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ubl ubY ubY.ubN u1R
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
def betaD (a ρ τ:ℤ):ℤ:=8*a+20*ρ-8*τ
def betaNodeL (k:ℕ)(a ρ τ:ℤ):ℤ:=betaD a ρ τ+u6J k
end
section
lemma uCba {k:ℕ} {a H ρ τ y θ γ m:ℤ}(B:BetaNodeOrders k a H ρ τ y θ γ m):
  (τ=0/\a<= betaD a ρ τ+uqe k) \/
  (0<τ/\(a<= betaD a ρ τ\/4*a<= betaD a ρ τ+4*H+16-4*uhx k)):=by
 have d:=B.leading_nonnegative;have g:=B.numerator_order;have e:=B.middle_lower;unfold betaD
 by_cases z:τ=0
 .have c:=B.off_numerator_pole z
  left;refine ⟨z,?_⟩
  unfold uqe at *;split_ifs at *<;>omega
 have f:=B.middle_wronskian_contact;have h:=B.wronskian_order;have i:y=1:=B.source_order.trans (ite_eq_left (by omega))
 have b:=B.third_term_alternative;unfold ufX uhx at *;split_ifs at *<;>omega
lemma uAeD {a H ρ τ y θ γ m:ℤ}(B:BetaExteriorOrders a H ρ τ y θ γ m):
  a<= betaD a ρ τ+3*y\/4*a<= betaD a ρ τ+4*H:=by
 have c:=B.middle_nonnegative;have ha:=B.leading_nonnegative;have d:=B.numerator_nonnegative;have f:=B.source_order;have e:=B.wronskian_order;have b:=B.middle_wronskian_contact;unfold betaD;rcases B.minimum_alternative with h|h|h<;>omega
lemma uAhi {a H ρ τ y θ γ m:ℤ}(B:BetaNodeOrders 2 a H ρ τ y θ γ m)(c:betaD a ρ τ=0)(d:0<τ):
  a+1<= H/\m<=2*τ-ρ-1:=by
 have ha:=B.leading_nonnegative;have g:=B.middle_high (by decide)
 have e:=B.middle_wronskian_contact;have j:=B.wronskian_order;have i:=B.determinant_order;have f:=B.plane_pole;have b:=B.third_term_alternative;have k:y=1:=B.source_order.trans (ite_eq_left d);norm_num[ufX,uhx] at e f b;unfold betaD at c;rcases b with h|h|h<;>omega
lemma uCRg {a H ρ τ y θ γ m:ℤ}(B:BetaNodeOrders 1 a H ρ τ y θ γ m)(c:betaD a ρ τ = -8):
  0<τ/\m<=2*τ-ρ-1:=by
 have ha:=B.leading_nonnegative;have f:=B.numerator_order;have e:=B.determinant_order;have d:=B.plane_pole;have b:=B.off_numerator_pole;norm_num[ufX,uqe] at d b;unfold betaD at c
 by_cases z:τ=0
 .have:=b z (by omega)
  omega
 omega
lemma uCB4 {a H ρ τ y θ γ m:ℤ}(B:BetaExteriorOrders a H ρ τ y θ γ m)(b:betaD a ρ τ=0)(d:0<τ):a<= H/\(8∣τ-> a%2=1->23<= a):=by
 have ha:=B.leading_nonnegative;have e:=B.middle_nonnegative;have f:=B.middle_wronskian_contact;have j:=B.wronskian_order;have g:=B.determinant_order;have i:=B.plane_pole;have k:=B.source_unit_at_denominator_root d;unfold betaD at b;have hm:2*τ-ρ<= m:=by rcases B.minimum_alternative with h|h|h<;>omega
 have c:=B.leading_parity
 by_cases h:a< m
 .have:=c h
  omega
 omega
lemma uD2Q {a H ρ τ y θ γ m:ℤ}(B:BetaNodeOrders 2 a H ρ τ y θ γ m)(c:betaD a ρ τ=0)(e: ¬ 0<τ):a=0:=by
 have ha:=B.leading_nonnegative;have d:=B.numerator_order;have b:=B.off_numerator_pole;norm_num[uqe] at b;unfold betaD at c
 by_contra n
 have h:=b (by omega) (by omega)
 omega
lemma uCDg {a H ρ τ y θ γ m:ℤ}(B:BetaNodeOrders 1 a H ρ τ y θ γ m)(b:betaD a ρ τ = -4):
  (τ=0→a=7->5<= H)/\(τ=4→a=1->1<= H):=by
 have wr:=B.wronskian_order;have c:=B.middle_wronskian_contact;have d:=B.third_term_alternative;have e:=B.source_order;have f:=B.middle_lower;have g:=B.leading_parity;have h:=B.middle_parity;norm_num[ufX,uhx] at c d;unfold betaD at b;constructor<;>intro t a0<;>split_ifs at e<;>omega
lemma uCB3 {a H ρ τ y θ γ m:ℤ}(B:BetaExteriorOrders a H ρ τ y θ γ m)(b:betaD a ρ τ=0)(c:0<τ)(e:a%2=1):8*τ<=3*a/\a<= H:=by
 have ha:=B.leading_nonnegative;have d:=B.middle_nonnegative;have f:=B.middle_wronskian_contact;have j:=B.wronskian_order;have g:=B.determinant_order;have i:=B.plane_pole;have k:=B.source_unit_at_denominator_root c;unfold betaD at b;have hm:2*τ-ρ<= m:=by rcases B.minimum_alternative with h|h|h<;>omega
 by_cases h:a< m
 .have:=B.leading_parity h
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
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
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
variable {D:ubN} {s:ubh D} {p q r:Fld[X]}
open scoped Classical
lemma uCaW (data:NativeFlatBetaData s p q r)(G:PlaceInputs D p q r)(i:I)(h:D.k i=3)(c:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  nodeLeading D i=1/\0< nodeROrder data i:=by
 obtain ⟨gamma,g4,form⟩:=data.rootK_form;have d:gamma≠0:=fun z=> ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
 have b:planeMap (C gamma)≠0:=fun z=> C_ne_zero.mpr d
  (IsFractionRing.injective Fld[X] E (by simpa [planeMap] using z))
 have e:=uBVD i h c G.middle p q r data.rootK
  (planeMap (C gamma)*data.R) data.rootK_ne (mul_ne_zero b data.R_ne)
  G.pSquare G.qSquare G.rSquare data.determinant form
 obtain ⟨a,_,rho⟩:=e;change 0< ord (BinaryIRSProfile.domain i) (planeMap (C gamma)*data.R) at rho;rw[ord_mul _ b data.R_ne,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero,zero_add] at rho;rw[ord_algebraMap] at a;exact ⟨a,rho⟩
end
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ubl ubY ubY.ubN u1R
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
attribute [local irreducible] Ndom
lemma uAZ0 {D:ubN} {S:ubh D} {p q r:Fld[X]}(data:NativeFlatBetaData S p q r)(G:PlaceInputs D p q r):
  ((D.gj 2).natDegree:ℤ)+4*spatialDegree data.R<=(D.W_F:ℤ)-5242874-4 \/
  3*((D.gj 2).natDegree:ℤ)+8*spatialDegree data.R+data.source.natDegree-
   8*(data.e.natDegree:ℤ)<=3*((D.W_F:ℤ)-5242874)-8:=by
 have a (P:Fld[X]) (hn:P≠0):planeMap P≠0:=
  fun z=> hn ((IsFractionRing.injective Fld[X] E) (by simpa using z))
 have an:=a _ D.ucc;have o:=a _ G.middle;have f:planeMap Ndom≠0:=a _ (fun h=> by have v:=udu;rw[h,natDegree_zero] at v;omega)
 have x:=data.degree_source;have k:planeMap data.source≠0:=a _ (fun h=> by rw[h,natDegree_zero] at x;omega)
 have i:=a _ data.d_ne;have de:=data.degree_d;let J:=planeMap (D.gj 2)*(planeMap Ndom)^3*planeMap data.source*data.R^4/(planeMap data.d)^8;have n₁:=mul_ne_zero an (pow_ne_zero 3 f);have j:=mul_ne_zero n₁ k;have n₃:=mul_ne_zero j (pow_ne_zero 4 data.R_ne);have n:J≠0:=div_ne_zero n₃ (pow_ne_zero 8 i)
 have jd:spatialDegree J=((D.gj 2).natDegree:ℤ)+4194304+data.source.natDegree +
   4*spatialDegree data.R-8*data.e.natDegree:=by
  unfold J
  rw[ufz n₃ (pow_ne_zero 8 i),uc8 j (pow_ne_zero 4 data.R_ne),
   uc8 n₁ k,uc8 an (pow_ne_zero 3 f),udA f,
   udA data.R_ne,udA i,spatialDegree_algebraMap,spatialDegree_algebraMap,
   spatialDegree_algebraMap,spatialDegree_algebraMap,udu]
  push_cast
  omega
 have s:=D.uh3 1;have t:=D.uh3 0;have w:=D.hWF_lo;norm_num[wY] at s t w;let T:=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2
 have c:J=T+planeMap (D.gj 0):=by
  change J=T+_;rw[data.quartic_value];change J=T+(T+J);rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have bound:=ukm (c ▸ n);rw[<-c,spatialDegree_algebraMap] at bound;rcases le_max_iff.mp bound with hT | hc
 .by_cases g:T=0
  .rw[g,zero_add] at c
   have h:=congrArg spatialDegree c;rw[spatialDegree_algebraMap] at h
   left;omega
  have b:planeValue S≠0:=by
   intro h;apply g;simp[T,h]
  have hn:=ukm g
  rw[uc8 an (pow_ne_zero 4 b),uc8 o (pow_ne_zero 2 b),
   udA b,udA b,spatialDegree_algebraMap,spatialDegree_algebraMap] at hn
  have hq:=data.degree_wronskian;have hc:=data.degree_coefficient_source G.middle;have m:=congrArg spatialDegree data.centre
  rw[uc8 (a _ G.qNonzero) (pow_ne_zero 2 b),udA b,
   spatialDegree_algebraMap,spatialDegree_algebraMap] at m
  have l:=natDegree_derivative_le (D.gj 1*D.gj 0);rw[<-G.rSquare,natDegree_pow] at l;have y:=l.trans ((Nat.sub_le _ _).trans natDegree_mul_le);norm_num only [Nat.cast_ofNat] at hn m;rcases le_max_iff.mp (hT.trans hn) with leftA | rightB
  .left;omega
  .right;omega
 .left;omega
