import ProximityPrize.SubmissionBinaryLower.BetaKOne42
import ProximityPrize.SubmissionBinaryLower.CrossPlan434
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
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
def uDh2 (j:Fin 5) (a H ρ m:ℤ):Prop:=
 match j.val with
 | 0=> a=2∧H=2∧ρ=0∧m=4
 | 1=> a=1∧H=1∧ρ=1∧m=3
 | 2=> a=0∧H=0∧ρ=2∧m=2
 | 3=> a=4∧H=0∧ρ=0∧m=4
 | _=> 6≤ a+H+2*ρ
section Native
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY
open ucB
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "emb" => algebraMap Fld L
local notation "I" => BinaryIRSProfile.Index
structure PlaceInputs (D:ubN) (p q r:Fld[X]):Prop where
 middle:D.gj 1≠0
 qNonzero:q≠0
 pSquare:p^2=(D.gj 2*D.gj 0).derivative
 qSquare:q^2=(D.gj 2*D.gj 1).derivative
 rSquare:r^2=(D.gj 1*D.gj 0).derivative
abbrev Outside (x:L):=
 ∀ i:BinaryIRSProfile.Index,emb (BinaryIRSProfile.domain i)≠x
noncomputable def leadingOrder (D:ubN) (x:L):ℤ:=
 ((D.gj 2).map emb).rootMultiplicity x
noncomputable def u2P (D:ubN) (x:L):ℤ:=
 ((D.gj 1).map emb).rootMultiplicity x
noncomputable def ROrder {D:ubN} {S:ubh D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (x:L):ℤ:=ord x (extend emb data.R)
structure TauTwoAssignment {D:ubN} {S:ubh D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (sites:Finset L) where
 tag:L→Fin 5
 pole:L→ℤ
 fits: ∀ x∈sites,uDh2 (tag x) (leadingOrder D x) (u2P D x)
  (ROrder data x) (pole x)
noncomputable def nodeMiddle (D:ubN) (i:I):ℤ:=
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
noncomputable def nodeROrder {D:ubN} {S:ubh D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (i:I):ℤ:=
 ord (BinaryIRSProfile.domain i) data.R
noncomputable def nodeLeading (D:ubN) (i:I):ℤ:=
 (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)
noncomputable def nodeTau {D:ubN} {S:ubh D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (i:I):ℤ:=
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
def uCCE (c:Fin 3) (a H rho tau m:ℤ):Prop:=
 match c.val with
 | 0=> 2*tau≤ m+rho
 | 1=> 8*tau+H≤2*m+4*rho+a
 | _=> 8*tau≤4*rho+a
noncomputable def tauOrder {D:ubN} {S:ubh D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (x:L):ℤ:=
 (data.d.map emb).rootMultiplicity x
structure ExteriorRootAssignment {D:ubN} {S:ubh D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (sites:Finset L) where
 tag:L→Fin 3
 m:L→ℤ
 positive: ∀ x∈sites,0< tauOrder data x
 shape: ∀ x∈sites,
  let a:=leadingOrder D x
  let H:=u2P D x
  let r:=ROrder data x
  let t:=tauOrder data x
  0≤ a∧0≤ H∧0≤ m x∧0≤ a+2*r∧m x≤2*(a+2*r)∧5*m x≤ a+H+8*t ∧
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
theorem uAVT (data:NativeFlatBetaData S p q r) (x:L):
  x∈betaRoots data↔0< tauOrder data x:=by
 have ne:=(Polynomial.map_ne_zero_iff (j).injective).mpr data.d_ne
 unfold betaRoots tauOrder
 rw[Multiset.mem_toFinset,mem_roots ne,←rootMultiplicity_pos ne]
 exact_mod_cast (Iff.rfl:(0<(data.d.map j).rootMultiplicity x)↔_)
theorem uAGs (data:NativeFlatBetaData S p q r) (i:I):
  tauOrder data (uh4 i)=nodeTau data i:=by
 unfold tauOrder nodeTau
 rw[show uh4 i=j (BinaryIRSProfile.domain i) from rfl]
 rw[←eq_rootMultiplicity_map (j).injective]
theorem uAi3 (data:NativeFlatBetaData S p q r) (i:I):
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
noncomputable def middleOrder (D:ubN) (x:L):ℤ:=
 ord x (J ((D.gj 1).map j)/J (Ndom.map j))
noncomputable def sourceOrder (data:NativeFlatBetaData S p q r) (x:L):ℤ:=
 (data.source.map j).rootMultiplicity x
theorem uBO6 (data:NativeFlatBetaData S p q r):
  ∑ x∈betaRoots data,tauOrder data x=(data.d.natDegree:ℤ):=by
 have h:=(uCZp data).2.2.2
 simp only[tauOrder,←Nat.cast_sum,betaRoots,h]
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
theorem uAVl (D:ubN) (i:I):
  leadingOrder D (uh4 i)=nodeLeading D i:=by
 unfold leadingOrder nodeLeading
 change (((D.gj 2).map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)=_
 rw[←eq_rootMultiplicity_map (jK).injective]
theorem uAi2 (D:ubN) (bn:D.gj 1≠0) (i:I):
  middleOrder D (uh4 i)=nodeMiddle D i:=by
 have Mn:Ndom≠0:=fun z=> by have e:=udu;rw[z,natDegree_zero] at e;omega
 have mapNe (t:Fld[X]) (tn:t≠0):planeMap t≠0:=by
  intro z
  exact tn ((IsFractionRing.injective Fld[X] (FractionRing Fld[X])) (by simpa using z))
 have h:=div_ne_zero (mapNe _ bn) (mapNe _ Mn)
 unfold middleOrder nodeMiddle
 change ord (jK (BinaryIRSProfile.domain i)) (J ((D.gj 1).map jK)/J (Ndom.map jK))=_
 rw[←extend_algebraMap jK (D.gj 1),←extend_algebraMap jK Ndom,←map_div₀]
 exact ord_extend jK _ _ h
theorem uAeI (D:ubN) (bn:D.gj 1≠0) (x:L) (out:Outside x):
  middleOrder D x=u2P D x:=by
 have unit:=u0m x out
 have mn:Ndom.map jK≠0:=fun z=> unit (by rw[z,eval_zero])
 have bn':=(Polynomial.map_ne_zero_iff (jK).injective).mpr bn
 unfold middleOrder u2P
 rw[uo4 _ bn' mn,rootMultiplicity_eq_zero unit,Nat.cast_zero,sub_zero]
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
theorem uCZq {D:ubN} {S:ubh D}
  {p q r:K[X]} (data:NativeFlatBetaData S p q r) (p0:S.P0=0) (m21:S.M21≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let tbl:=uABD S p0 m21
  q.natDegree+2*S.D2.natDegree=
   5*((S.p.comp (X^2)).natDegree/2)+tbl.K1.natDegree+tbl.Lam1.natDegree ∧
  spatialDegree data.rootK+2097152=
   ((S.p.comp (X^2)).natDegree/2:ℕ)+tbl.Lam1.natDegree+tbl.M0s.natDegree:=by
 let tbl:=uABD S p0 m21
 refine ⟨uCZK tbl q qn q2,?_⟩
 have d:=data.uBkw p2 q2 r2
 have f:=congrArg natDegree tbl.hQ2_fac
 rw[natDegree_pow,natDegree_mul tbl.hLam1_ne tbl.hM0s_ne] at f
 have δ:=ujX S.p
 change spatialDegree data.rootK+2097152=
  ((S.p.comp (X^2)).natDegree/2:ℕ)+tbl.Lam1.natDegree+tbl.M0s.natDegree
 omega
end
section
open Polynomial ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
theorem uCZk {D:ubN} {S:ubh D}
  {p q r:K[X]} (data:NativeFlatBetaData S p q r):
  let f:=algebraMap K (AlgebraicClosure K)
  ∃ j:ℕ,∃ d₀ e₀:K[X],j≤18∧d₀≠0∧e₀≠0∧IsCoprime d₀ e₀ ∧
   data.d=d₀^(2^j)∧data.e=e₀^(2^j)∧(d₀*e₀).derivative≠0 ∧
   (d₀*e₀).derivative.natDegree≤ e₀.natDegree+data.source.natDegree/(2^(j+3)) ∧
   d₀.natDegree≤(data.d.map f).roots.toFinset.card+(d₀*e₀).derivative.natDegree ∧
   ∀ x:AlgebraicClosure K,((data.d.map f).rootMultiplicity x)=2^j*((d₀.map f).rootMultiplicity x):=by
 dsimp only
 let Level (j:ℕ):Prop:= ∃ d e:K[X],data.d=d^(2^j)∧data.e=e^(2^j)
 have hasLevel:Level 0:=⟨data.d,data.e,by simp⟩
 have bound (j:ℕ) (h:Level j):j≤18:=by
  obtain ⟨d,e,df,ef⟩:=h
  have eq:=data.degree_d
  rw[df,ef,natDegree_pow,natDegree_pow] at eq
  have e₁:2^j∣(2^j)*d.natDegree:=dvd_mul_right _ _
  have e₂:2^j∣(2^j)*e.natDegree:=dvd_mul_right _ _
  have out:=Nat.dvd_sub e₁ e₂
  rw[show (2:ℕ)^j*d.natDegree-(2:ℕ)^j*e.natDegree=262144 by omega] at out
  have le:(2:ℕ)^j≤2^18:=Nat.le_of_dvd (by decide:0<262144) out
  by_contra! late
  exact (not_le_of_gt (pow_lt_pow_right₀ (by decide:(1:ℕ)<2) late)) le
 let j:=Nat.findGreatest Level 18
 have jh:j≤18:=Nat.findGreatest_le _
 obtain ⟨d₀,e₀,df,ef⟩:Level j:=Nat.findGreatest_spec (by decide:0≤18) hasLevel
 have pos:0<(2:ℕ)^j:=by positivity
 have dn:d₀≠0:=fun z=> data.d_ne (by rw[df,z,zero_pow (Nat.ne_of_gt pos)])
 have en:e₀≠0:=fun z=> data.e_ne (by rw[ef,z,zero_pow (Nat.ne_of_gt pos)])
 have dD:d₀∣data.d:=by rw[df];simpa only [pow_one] using (pow_dvd_pow d₀ pos)
 have eD:e₀∣data.e:=by rw[ef];simpa only [pow_one] using (pow_dvd_pow e₀ pos)
 have cop:=(data.coprime.of_isCoprime_of_dvd_left dD).of_isCoprime_of_dvd_right eD
 have diff:(d₀*e₀).derivative≠0:=by
  intro z
  obtain ⟨da,ea⟩:=(uAtG cop).mp z
  obtain ⟨d₁,dR⟩:=(uiP _).mp da
  obtain ⟨e₁,eR⟩:=(uiP _).mp ea
  have next:Level (j+1):=by
   refine ⟨d₁,e₁,?_,?_⟩
   ·rw[df,dR,←pow_mul,pow_succ,Nat.mul_comm 2]
   ·rw[ef,eR,←pow_mul,pow_succ,Nat.mul_comm 2]
  have impossible:j+1≤ j:=Nat.le_findGreatest (bound _ next) next
  omega
 have source:data.source=Ndom*e₀^(2^(j+3))+d₀^(2^(j+3)):=by
  rw[data.source_form,df,ef,←pow_mul,←pow_mul,pow_add]<;>rfl
 obtain ⟨low,high,lo,hi,linear,split⟩:=usP (j+3) (by omega)
 have cap:=uASE (j+3) Ndom low high d₀ e₀ data.source ⟨lo,hi⟩ en linear split source
 let f:=algebraMap K (AlgebraicClosure K)
 have nz (p:K[X]) (pn:p≠0):p.map f≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr pn
 have mapDiff:((d₀.map f)*(e₀.map f)).derivative=((d₀*e₀).derivative).map f:=by
  rw[←Polynomial.map_mul,derivative_map]
 have roots:(d₀.map f).roots.toFinset=(data.d.map f).roots.toFinset:=by
  ext x
  rw[Multiset.mem_toFinset,Multiset.mem_toFinset,mem_roots (nz _ dn),mem_roots (nz _ data.d_ne)]
  change (d₀.map f).eval x=0↔(data.d.map f).eval x=0
  rw[df,Polynomial.map_pow,eval_pow]
  constructor
  ·intro z
   rw[z,zero_pow (Nat.ne_of_gt pos)]
  ·intro z
   by_contra h
   exact pow_ne_zero _ h z
 have budget:=uBVC (d₀.map f) (e₀.map f) (nz _ dn) (nz _ en)
  (by rw[mapDiff];exact nz _ diff)
 rw[mapDiff,roots,natDegree_map_eq_of_injective f.injective,natDegree_map_eq_of_injective f.injective] at budget
 refine ⟨j,d₀,e₀,jh,dn,en,cop,df,ef,diff,cap,budget,?_⟩
 intro x
 change ((data.d.map f).rootMultiplicity x)=2^j*((d₀.map f).rootMultiplicity x)
 rw[df,Polynomial.map_pow]
 generalize 2^j=n
 induction n with
 | zero=> rw[pow_zero,←map_one (C:AlgebraicClosure K→+*(AlgebraicClosure K)[X]),rootMultiplicity_C,zero_mul]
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
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
structure NativeRootLevel (data:NativeFlatBetaData S p q r) where
 j:ℕ
 d0:Fld[X]
 e0:Fld[X]
 level_bound:j≤18
 d_nonzero:d0≠0
 e_nonzero:e0≠0
 reduced:IsCoprime d0 e0
 numerator:data.d=d0^(2^j)
 denominator:data.e=e0^(2^j)
 derivative_nonzero:(d0*e0).derivative≠0
 derivative_cap:(d0*e0).derivative.natDegree≤ e0.natDegree+data.source.natDegree/(2^(j+3))
 root_budget:d0.natDegree≤(betaRoots data).card+(d0*e0).derivative.natDegree
 multiplicity: ∀ x:L,(data.d.map jK).rootMultiplicity x=2^j*((d0.map jK).rootMultiplicity x)
theorem uCaf (data:NativeFlatBetaData S p q r):Nonempty (NativeRootLevel data):=by
 obtain ⟨j,d0,e0,bound,dn,en,red,ds,es,df,cap,rc,rm⟩:=uCZk data
 exact ⟨⟨j,d0,e0,bound,dn,en,red,ds,es,df,cap,rc,rm⟩⟩
namespace NativeRootLevel
variable {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data)
def order:ℕ:=2^F.j
theorem order_pos:0< F.order:=by unfold order;positivity
theorem root_order (x:L):
  tauOrder data x=(F.order:ℤ)*((F.d0.map jK).rootMultiplicity x:ℤ):=by
 have e:=F.multiplicity x
 unfold tauOrder order
 exact_mod_cast e
theorem u45 (x:L):(F.order:ℤ)∣tauOrder data x:=
 ⟨(F.d0.map jK).rootMultiplicity x,F.root_order x⟩
theorem uDIO:
  (∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1))=
   (F.d0.natDegree:ℚ)-(betaRoots data).card:=by
 have gd:(data.d.natDegree:ℤ)=(F.order:ℤ)*F.d0.natDegree:=by
  have df:=F.numerator
  rw[df,natDegree_pow]
  simp only[order,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 have g:=congrArg (fun n:ℤ=>(n:ℚ)) (uBO6 data)
 have gdq:=congrArg (fun n:ℤ=>(n:ℚ)) gd
 push_cast at g gdq
 have no:(F.order:ℚ)≠0:=by exact_mod_cast Nat.ne_of_gt F.order_pos
 rw[Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_const,nsmul_eq_mul,mul_one,g,gdq]
 field_simp
theorem uBlF:
  (∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1))≤
   (data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ)):=by
 rw[F.uDIO]
 have cap:=F.derivative_cap
 have deg:=F.root_budget
 have divQ:((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)≤
   (data.source.natDegree:ℚ)/(8*(F.order:ℚ)):=by
  have hp:(0:ℚ)<(F.order:ℚ):=by exact_mod_cast F.order_pos
  have op:(0:ℚ)<8*(F.order:ℚ):=mul_pos (by norm_num) hp
  apply (le_div_iff₀ op).2
  have w:=Nat.div_mul_le_self data.source.natDegree (2^(F.j+3))
  have f:(2^(F.j+3):ℕ)=8*F.order:=by unfold order;rw[pow_add];ring
  have fQ:((2^(F.j+3):ℕ):ℚ)=8*(F.order:ℚ):=by exact_mod_cast f
  have wQ:((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)*
    ((2^(F.j+3):ℕ):ℚ)≤ data.source.natDegree:=by exact_mod_cast w
  simpa only [fQ] using wQ
 have eNat:data.e.natDegree=F.order*F.e0.natDegree:=by
  rw[F.denominator,natDegree_pow,order]
 have eQ:(data.e.natDegree:ℚ)/(F.order:ℚ)=F.e0.natDegree:=by
  rw[eNat,Nat.cast_mul]
  field_simp[show (F.order:ℚ)≠0 by exact_mod_cast Nat.ne_of_gt F.order_pos]
 have dQ:(F.d0.natDegree:ℚ)≤(betaRoots data).card+(F.d0*F.e0).derivative.natDegree:=by exact_mod_cast deg
 have cQ:((F.d0*F.e0).derivative.natDegree:ℚ)≤ F.e0.natDegree+
   ((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ):=by exact_mod_cast cap
 linarith only[divQ,eQ,dQ,cQ]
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
def betaNodeL (k:ℕ) (a ρ τ:ℤ):ℤ:=betaD a ρ τ+u6J k
end
section
theorem uCba {k:ℕ} {a H ρ τ y θ γ m:ℤ}
  (B:BetaNodeOrders k a H ρ τ y θ γ m):
  (τ=0∧a≤ betaD a ρ τ+uqe k) ∨
  (0<τ∧(a≤ betaD a ρ τ∨4*a≤ betaD a ρ τ+4*H+16-4*uhx k)):=by
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_order
 have hh:=B.middle_lower
 unfold betaD
 by_cases z:τ=0
 ·have off:=B.off_numerator_pole z
  left;refine ⟨z,?_⟩
  unfold uqe at *
  split_ifs at *<;>omega
 have hm:=B.middle_wronskian_contact
 have hw:=B.wronskian_order
 have hy:y=1:=B.source_order.trans (ite_eq_left (by omega))
 have alt:=B.third_term_alternative
 unfold ufX uhx at *
 split_ifs at *<;>omega
theorem uAeD {a H ρ τ y θ γ m:ℤ} (B:BetaExteriorOrders a H ρ τ y θ γ m):
  a≤ betaD a ρ τ+3*y∨4*a≤ betaD a ρ τ+4*H:=by
 have hh:=B.middle_nonnegative
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_nonnegative
 have hy:=B.source_order
 have hw:=B.wronskian_order
 have hc:=B.middle_wronskian_contact
 unfold betaD
 rcases B.minimum_alternative with h|h|h<;>omega
theorem uAhi {a H ρ τ y θ γ m:ℤ}
  (B:BetaNodeOrders 2 a H ρ τ y θ γ m)
  (hard:betaD a ρ τ=0) (pos:0<τ):
  a+1≤ H∧m≤2*τ-ρ-1:=by
 have ha:=B.leading_nonnegative
 have hmid:=B.middle_high (by decide)
 have hc:=B.middle_wronskian_contact
 have hw:=B.wronskian_order
 have hd:=B.determinant_order
 have hp:=B.plane_pole
 have hmin:=B.third_term_alternative
 have hy:y=1:=B.source_order.trans (ite_eq_left pos)
 norm_num[ufX,uhx] at hc hp hmin
 unfold betaD at hard
 rcases hmin with h|h|h<;>omega
theorem uCRg {a H ρ τ y θ γ m:ℤ}
  (B:BetaNodeOrders 1 a H ρ τ y θ γ m) (hard:betaD a ρ τ = -8):
  0<τ∧m≤2*τ-ρ-1:=by
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_order
 have hγ:=B.determinant_order
 have hp:=B.plane_pole
 have ho:=B.off_numerator_pole
 norm_num[ufX,uqe] at hp ho
 unfold betaD at hard
 by_cases z:τ=0
 ·have:=ho z (by omega)
  omega
 omega
theorem uCB4 {a H ρ τ y θ γ m:ℤ}
  (B:BetaExteriorOrders a H ρ τ y θ γ m) (hard:betaD a ρ τ=0)
  (pos:0<τ):a≤ H∧(8∣τ→ a%2=1→23≤ a):=by
 have ha:=B.leading_nonnegative
 have hmid:=B.middle_nonnegative
 have hc:=B.middle_wronskian_contact
 have hw:=B.wronskian_order
 have hd:=B.determinant_order
 have hp:=B.plane_pole
 have hy:=B.source_unit_at_denominator_root pos
 unfold betaD at hard
 have hm:2*τ-ρ≤ m:=by rcases B.minimum_alternative with h|h|h<;>omega
 have par:=B.leading_parity
 by_cases h:a< m
 ·have:=par h
  omega
 omega
theorem uD2Q {a H ρ τ y θ γ m:ℤ} (B:BetaNodeOrders 2 a H ρ τ y θ γ m)
  (hard:betaD a ρ τ=0) (nt: ¬ 0<τ):a=0:=by
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_order
 have hp:=B.off_numerator_pole
 norm_num[uqe] at hp
 unfold betaD at hard
 by_contra n
 have h:=hp (by omega) (by omega)
 omega
theorem uCDg {a H ρ τ y θ γ m:ℤ}
  (B:BetaNodeOrders 1 a H ρ τ y θ γ m) (hard:betaD a ρ τ = -4):
  (τ=0→a=7→5≤ H)∧(τ=4→a=1→1≤ H):=by
 have wr:=B.wronskian_order
 have hc:=B.middle_wronskian_contact
 have hm:=B.third_term_alternative
 have hy:=B.source_order
 have hh:=B.middle_lower
 have lp:=B.leading_parity
 have mp:=B.middle_parity
 norm_num[ufX,uhx] at hc hm
 unfold betaD at hard
 constructor<;>intro t a0<;>split_ifs at hy<;>omega
theorem uCB3 {a H ρ τ y θ γ m:ℤ}
  (B:BetaExteriorOrders a H ρ τ y θ γ m) (hard:betaD a ρ τ=0)
  (pos:0<τ) (odd:a%2=1):8*τ≤3*a∧a≤ H:=by
 have ha:=B.leading_nonnegative
 have hmid:=B.middle_nonnegative
 have hc:=B.middle_wronskian_contact
 have hw:=B.wronskian_order
 have hd:=B.determinant_order
 have hp:=B.plane_pole
 have hy:=B.source_unit_at_denominator_root pos
 unfold betaD at hard
 have hm:2*τ-ρ≤ m:=by rcases B.minimum_alternative with h|h|h<;>omega
 by_cases h:a< m
 ·have:=B.leading_parity h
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
theorem uCaW (data:NativeFlatBetaData s p q r)
  (G:PlaceInputs D p q r) (i:I) (h:D.k i=3)
  (primitive:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  nodeLeading D i=1∧0< nodeROrder data i:=by
 obtain ⟨gamma,g4,form⟩:=data.rootK_form
 have gn:gamma≠0:=fun z=> ue4.2.1 (by rw[←g4,z,zero_pow (by decide)])
 have ge:planeMap (C gamma)≠0:=fun z=> C_ne_zero.mpr gn
  (IsFractionRing.injective Fld[X] E (by simpa [planeMap] using z))
 have e:=uBVD i h primitive G.middle p q r data.rootK
  (planeMap (C gamma)*data.R) data.rootK_ne (mul_ne_zero ge data.R_ne)
  G.pSquare G.qSquare G.rSquare data.determinant form
 obtain ⟨a,_,rho⟩:=e
 change 0< ord (BinaryIRSProfile.domain i) (planeMap (C gamma)*data.R) at rho
 rw[ord_mul _ ge data.R_ne,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero,zero_add] at rho
 rw[ord_algebraMap] at a
 exact ⟨a,rho⟩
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
theorem uAZ0 {D:ubN} {S:ubh D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r):
  ((D.gj 2).natDegree:ℤ)+4*spatialDegree data.R≤(D.W_F:ℤ)-5242874-4 ∨
  3*((D.gj 2).natDegree:ℤ)+8*spatialDegree data.R+data.source.natDegree-
   8*(data.e.natDegree:ℤ)≤3*((D.W_F:ℤ)-5242874)-8:=by
 have nz (P:Fld[X]) (hn:P≠0):planeMap P≠0:=
  fun z=> hn ((IsFractionRing.injective Fld[X] E) (by simpa using z))
 have an:=nz _ D.ucc
 have bn:=nz _ G.middle
 have Mn:planeMap Ndom≠0:=nz _ (fun h=> by have hm:=udu;rw[h,natDegree_zero] at hm;omega)
 have ys:=data.degree_source
 have Yn:planeMap data.source≠0:=nz _ (fun h=> by rw[h,natDegree_zero] at ys;omega)
 have dn:=nz _ data.d_ne
 have de:=data.degree_d
 let J:=planeMap (D.gj 2)*(planeMap Ndom)^3*planeMap data.source*data.R^4/(planeMap data.d)^8
 have n₁:=mul_ne_zero an (pow_ne_zero 3 Mn)
 have n₂:=mul_ne_zero n₁ Yn
 have n₃:=mul_ne_zero n₂ (pow_ne_zero 4 data.R_ne)
 have Jn:J≠0:=div_ne_zero n₃ (pow_ne_zero 8 dn)
 have jd:spatialDegree J=((D.gj 2).natDegree:ℤ)+4194304+data.source.natDegree +
   4*spatialDegree data.R-8*data.e.natDegree:=by
  unfold J
  rw[ufz n₃ (pow_ne_zero 8 dn),uc8 n₂ (pow_ne_zero 4 data.R_ne),
   uc8 n₁ Yn,uc8 an (pow_ne_zero 3 Mn),udA Mn,
   udA data.R_ne,udA dn,spatialDegree_algebraMap,spatialDegree_algebraMap,
   spatialDegree_algebraMap,spatialDegree_algebraMap,udu]
  push_cast
  omega
 have hB:=D.uh3 1
 have hC:=D.uh3 0
 have wf:=D.hWF_lo
 norm_num[wY] at hB hC wf
 let T:=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2
 have quartic:J=T+planeMap (D.gj 0):=by
  change J=T+_
  rw[data.quartic_value]
  change J=T+(T+J)
  rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have bound:=ukm (quartic ▸ Jn)
 rw[←quartic,spatialDegree_algebraMap] at bound
 rcases le_max_iff.mp bound with hT | hc
 ·by_cases Tz:T=0
  ·rw[Tz,zero_add] at quartic
   have h:=congrArg spatialDegree quartic
   rw[spatialDegree_algebraMap] at h
   left;omega
  have vn:planeValue S≠0:=by
   intro h
   apply Tz
   simp[T,h]
  have hn:=ukm Tz
  rw[uc8 an (pow_ne_zero 4 vn),uc8 bn (pow_ne_zero 2 vn),
   udA vn,udA vn,spatialDegree_algebraMap,spatialDegree_algebraMap] at hn
  have hq:=data.degree_wronskian
  have hc:=data.degree_coefficient_source G.middle
  have hr:=congrArg spatialDegree data.centre
  rw[uc8 (nz _ G.qNonzero) (pow_ne_zero 2 vn),udA vn,
   spatialDegree_algebraMap,spatialDegree_algebraMap] at hr
  have hd:=natDegree_derivative_le (D.gj 1*D.gj 0)
  rw[←G.rSquare,natDegree_pow] at hd
  have boundR:=hd.trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  norm_num only [Nat.cast_ofNat] at hn hr
  rcases le_max_iff.mp (hT.trans hn) with leftA | rightB
  ·left;omega
  ·right;omega
 ·left;omega
end ProximityPrize.SubmissionBinaryLower.ufn
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAQa
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2∧exceptional f i
private theorem ue9 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 1,((3000:ℤ)+3*i+1))=3001:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 1,((3000:ℤ)+3*i+1)*(2*(i:ℤ)+17235+5*i+1))=51725236:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 3000 17235 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 3000 17235 T H (fun _=> 1) (fun _=> 2)) ≤
   n*(6002*((T:ℤ)+1)+51725236*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 3000 17235 T H i.val).card:ℤ)-(auxBox 3000 17235 T H 2 i.val).card)) ≤
    6002*((T:ℤ)+1)+51725236*H:=by
  have hsum:(∑ i∈Finset.range 1,((3000:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(17235+5*(i:ℤ)+1)*H)) =
    6002*((T:ℤ)+1)+51725236*H:=by
   have hsplit:(∑ i∈Finset.range 1,((3000:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(17235+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((3000:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((3000:ℤ)+3*i+1)*(2*(i:ℤ)+17235+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤17235+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((3000:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 3000 17235 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 3000 17235 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 3000 17235 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 3000 17235 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(4800*A+1380*(regular f).card+1200*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4800+(if i∈regular f then 1380 else 0)+(if i∈three f then 1200 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1380 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (19967147519:ℤ)-2760*(n₀+n₁)-360*n₃-2758*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3000:ℤ)*(T+1)-q*(localMoment m 3000) -
  ((rankKerD (m-k) 2999:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2999))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=624561100*q
 (W+1)*((T+1)*42715118-q*368086848806-h*4502249500) -
  (T+1)*385966603424751450+q*4116016681594485869500+h*74285259066844274750 -
  tau*((T+1)*4502249500-q*70844020882000-h*6754499249500)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=624561100*q
 (W-WF+2)*((T-H+1)*42688884-q*367754061660-h*4497749500) -
  (T-H+1)*385617651203823384+q*4111113265293180432660+h*74189787902600249750 -
  tau*((T-H+1)*4497749500-q*70752972385000-h*6745499250500)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=624561100*q
 n₀*localCost q T H 4800 0 +
 n₁*localCost q T H 4800 1 +
 nₑ*localCost q T H 4801 2 +
 nᵣ*localCost q T H 6180 2 +
 n₃*localCost q T H 6000 3 +
 nᵣ*(feeRows 6180 3000 1380 14235)*((T:ℤ)+3000*H+1) +
 nₑ*(6002*((T:ℤ)+1)+51725236*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(14235+3000)+3000*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(14235+3000-5)+2999*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤522962) (ec:E+3*n₃≤275570)
  (tight42:1000*t+1317*(n₀+n₁)≤319855000+1145*n₃) (upper:t≤421126) (ht:tau≤t)
  (row:283206*1000000≤1000000*t+2276421*n₀+1138094*n₁-1113172*n₃-105408*tau+125*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    uA43.1,uA43.2,
    uA42.1,uA42.2,
    uA45.1,uA45.2,
    uA4z.1,uA4z.2,
    uA6J.1,uA6J.2,
    uA6I.1,uA6I.2,
    uA57.1,uA57.2,
    uA55.1,uA55.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugr (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau:ℤ) (pass:udx q t n₀ n₁ n₃ E tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(4800*1476980+1380*nr+1200*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(4800*1476980+1380*nr+1200*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*4800 else 0) +
    (if i∈regular f then 2*1380 else 0) +
    (if i∈three f then 2*1200 else 0) +
    (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476980:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476980≤a)=>
  (by omega:2*(4800*1476980+1380*r+1200*t+1*e)-1 <
   a*(2*4800)+r*(2*1380)+t*(2*1200)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (4800+r+t+e) k 3000≤l+2*r):
  (2*4800:ℤ)+2*(t:ℤ)+2*(e:ℤ)+3000*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf≤5664000) (h2:ne+3*nt≤275570)
  (h3:w+2*1380*nr≤2*(4800*1476980+1380*nr+1200*nt+1*ne)-1+3000*(wf-1048574)):
  w≤28245740403:=by
 omega
private theorem ufw {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5664000) (charge:(excTwo f).card+3*(three f).card≤275570)
  (wt:ubm Q wY+2*1380*(regular f).card≤weight f+3000*(f.WF-(wY-1))):
  ubm Q wY≤28245740403:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476980:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤275570)
  (wt:ubm Q wY+2*1380*(regular f).card≤weight f+3000*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 3000≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2760 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4800:ℤ)*((Az.card:ℤ)-(A:ℤ))≤242051140:=by
 classical
 have site (i:I):
   (9600:ℤ)+(if i∈three f then (2400:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+3000*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1380 else 0) (if i∈three f then 1200 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+2760*((regular f).card:ℤ) ≤
   2*(4800*1476980+1380*((regular f).card:ℤ)+1200*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+3000*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(4800*1476980+1380*(regular f).card+1200*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(4800*1476980+1380*r+1200*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(4800*1476980+1380*((regular f).card:ℤ)+1200*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476980:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤80500:=by omega
 have hEC:((excTwo f).card:ℤ)≤275570:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(4800:ℤ)*((Az.card:ℤ)-(1476980:ℕ))≤(242051140:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 4800 0 +
   (count f.k 1:ℤ)*localCost q T H 4800 1 +
   (exceptionalCount f:ℤ)*localCost q T H 4801 2 +
   ((regular f).card:ℤ)*localCost q T H 6180 2 +
   (count f.k 3:ℤ)*localCost q T H 6000 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 4800 0 else 0) +
   (if i∈s1 then localCost q T H 4800 1 else 0) +
   (if i∈s2e then localCost q T H 4801 2 else 0) +
   (if i∈s2r then localCost q T H 6180 2 else 0) +
   (if i∈s3 then localCost q T H 6000 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=6180∧missDepth f i=1380:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 2 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤7381:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card≤count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r≤c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤624561100*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf≤5664000):
  wf≤2*(4800*1476980+1380*r+1200*t+1*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(14235+3000)+h*3000≤624561100*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(14235+3000-5)+h*2999≤624561100*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤7381):
  q*(3000+2*pd)≤624561100*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤7381):
  q*(2999+2*(pd-k))≤624561100*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤624561100*q+3000*H):d≤624687100*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n→ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.Tests (a j) s v J T)) =
  n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5664000) (n3:(three f).card≤91857)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=624561100*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤275570:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476980:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(14235+3000)+3000*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1476980:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(14235+3000-5)+2999*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(14235+3000)+h*3000≤T+1:=ugw hq height hseed
 have cr:q*(14235+3000-5)+h*2999≤T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 3000 q T 14235 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 3000 q T 14235 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 3000 q T 14235 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2999 q (T-H) 14231 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2999 q (T-H) 14231 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2999 q (T-H) 14231 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 3000 q T 14235 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2999 q (T-H) 14231 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 3000 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2999 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(3000+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(2999+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 3000 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2999 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2999 q (T-H) 14231 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 6180 3000 1380 14235)*((T:ℤ)+3000*H+1) +
    (exceptionalCount f:ℤ)*(6002*((T:ℤ)+1)+51725236*H)) <
   rectangleDimension 1048575 (weight f) 3000 q T 14235 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 6180 3000 1380 14235 (T+3000*H)):ℤ) =
   (feeRows 6180 3000 1380 14235:ℤ)*((T:ℤ)+3000*H+1):=by
  rw[ubo.card_tests 6180 3000 1380 14235 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3000 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 6180 3000 1380 14235 (T+3000*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 3000 17235 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2999 q (T-H) 14231 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3000 q T 14235 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2999 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 3000 17235 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3000 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 3000 1380 14235 (T+3000*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 3000 17235 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2999 q (T-mixed q f.F) 14231 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3000 q T 14235 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2999 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 3000 17235 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 3000 1380 14235 (T+3000*H))) =
    (regular f).card*Fintype.card (ubo.Tests 6180 3000 1380 14235 (T+3000*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2999 q (T-mixed q f.F) 14231 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2999 q (T-H) 14231 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1380:ℕ)=1380:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1380=missDepth f i)∨(∃ j,e j=i∧1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=upP
  (J:=14235) (JB:=17235) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1380 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1380) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤624687100*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤275570:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY≤28245740403:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4800:ℤ)*((Az z).card-(A:ℤ))≤242051140:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 4800 26235 (624687100*q) 28245740403 242051140
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.uAQa
end
