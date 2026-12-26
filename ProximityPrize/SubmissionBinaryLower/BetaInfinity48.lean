import ProximityPrize.SubmissionBinaryLower.BetaKOne42

set_option Elab.async false

set_option linter.all false

section
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
open scoped Classical BigOperators
structure ExteriorPole where
 order:ℤ
 sourceOrder:ℤ
 leading:ℤ
 middle:ℤ
def tauTwoClass (j:Fin 5) (a H ρ m:ℤ):Prop:=
 match j.val with
 | 0=> a=2∧H=2∧ρ=0∧m=4
 | 1=> a=1∧H=1∧ρ=1∧m=3
 | 2=> a=0∧H=0∧ρ=2∧m=2
 | 3=> a=4∧H=0∧ρ=0∧m=4
 | _=> 6≤ a+H+2*ρ
section Native
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common
open B6407TerminalResultant
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "emb" => algebraMap Fld L
local notation "I" => BinaryIRSProfile.Index
structure PlaceInputs (D:KerD45Data) (p q r:Fld[X]):Prop where
 middle:D.gj 1≠0
 qNonzero:q≠0
 pSquare:p^2=(D.gj 2*D.gj 0).derivative
 qSquare:q^2=(D.gj 2*D.gj 1).derivative
 rSquare:r^2=(D.gj 1*D.gj 0).derivative
abbrev Outside (x:L):=
 ∀ i:BinaryIRSProfile.Index,emb (BinaryIRSProfile.domain i)≠x
noncomputable def leadingOrder (D:KerD45Data) (x:L):ℤ:=
 ((D.gj 2).map emb).rootMultiplicity x
noncomputable def middleExteriorOrder (D:KerD45Data) (x:L):ℤ:=
 ((D.gj 1).map emb).rootMultiplicity x
noncomputable def ROrder {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (x:L):ℤ:=ord x (extend emb data.R)
structure TauTwoAssignment {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (sites:Finset L) where
 tag:L→Fin 5
 pole:L→ℤ
 fits: ∀ x∈sites,tauTwoClass (tag x) (leadingOrder D x) (middleExteriorOrder D x)
  (ROrder data x) (pole x)
noncomputable def nodeMiddle (D:KerD45Data) (i:I):ℤ:=
 ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom)
end Native
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6407NativePlace B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def nodeROrder {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (i:I):ℤ:=
 ord (BinaryIRSProfile.domain i) data.R
noncomputable def nodeLeading (D:KerD45Data) (i:I):ℤ:=
 (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)
noncomputable def nodeTau {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (i:I):ℤ:=
 data.d.rootMultiplicity (BinaryIRSProfile.domain i)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6407NativePlace B6407Table4Common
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
open B6407Table4Common B6407NativePlace B6407TerminalResultant
open scoped Classical BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2500000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "emb" => algebraMap Fld L
def exteriorRootClass (c:Fin 3) (a H rho tau m:ℤ):Prop:=
 match c.val with
 | 0=> 2*tau≤ m+rho
 | 1=> 8*tau+H≤2*m+4*rho+a
 | _=> 8*tau≤4*rho+a
noncomputable def tauOrder {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (x:L):ℤ:=
 (data.d.map emb).rootMultiplicity x
structure ExteriorRootAssignment {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (sites:Finset L) where
 tag:L→Fin 3
 m:L→ℤ
 positive: ∀ x∈sites,0< tauOrder data x
 shape: ∀ x∈sites,
  let a:=leadingOrder D x
  let H:=middleExteriorOrder D x
  let r:=ROrder data x
  let t:=tauOrder data x
  0≤ a∧0≤ H∧0≤ m x∧0≤ a+2*r∧m x≤2*(a+2*r)∧5*m x≤ a+H+8*t ∧
   exteriorRootClass (tag x) a H r t (m x)
structure ExteriorRootTotals where
 tau:ℤ
 count:ℤ
 leading:ℤ
 middle:ℤ
 planePole:ℤ
 ROrder:ℤ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 2200000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6407Table4Common B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 3200000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
noncomputable def betaRoots (data:NativeFlatBetaData S p q r):Finset L:=
 (data.d.map j).roots.toFinset
theorem mem_betaRoots (data:NativeFlatBetaData S p q r) (x:L):
  x∈betaRoots data↔0< tauOrder data x:=by
 have ne:=(Polynomial.map_ne_zero_iff (j).injective).mpr data.d_ne
 unfold betaRoots tauOrder
 rw[Multiset.mem_toFinset,mem_roots ne,←rootMultiplicity_pos ne]
 exact_mod_cast (Iff.rfl:(0<(data.d.map j).rootMultiplicity x)↔_)
theorem node_tau_mapped (data:NativeFlatBetaData S p q r) (i:I):
  tauOrder data (nativeDomainEmbedding i)=nodeTau data i:=by
 unfold tauOrder nodeTau
 rw[show nativeDomainEmbedding i=j (BinaryIRSProfile.domain i) from rfl]
 rw[←eq_rootMultiplicity_map (j).injective]
theorem node_rOrder_mapped (data:NativeFlatBetaData S p q r) (i:I):
  ROrder data (nativeDomainEmbedding i)=nodeROrder data i:=by
 exact ord_extend j _ _ data.R_ne
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2600000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
structure BigPoleTotals where
 count:ℤ
 leading:ℤ
 middle:ℤ
 pole:ℤ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407TerminalResultant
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
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
noncomputable def betaFirstDegree (data:NativeFlatBetaData S p q r):ℤ:=
 spatialDegree (rationalOdd (nativeBetaCoefficient D)/(planeMap data.e)^4)
noncomputable def middleOrder (D:KerD45Data) (x:L):ℤ:=
 ord x (J ((D.gj 1).map j)/J (Ndom.map j))
noncomputable def sourceOrder (data:NativeFlatBetaData S p q r) (x:L):ℤ:=
 (data.source.map j).rootMultiplicity x
theorem tau_exact_degree (data:NativeFlatBetaData S p q r):
  ∑ x∈betaRoots data,tauOrder data x=(data.d.natDegree:ℤ):=by
 have h:=(native_beta_source_root_partition data).2.2.2
 simp only[tauOrder,←Nat.cast_sum,betaRoots,h]
end
section
open B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3300000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
local notation "J" => algebraMap L[X] (FractionRing L[X])
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
theorem node_leading_mapped (D:KerD45Data) (i:I):
  leadingOrder D (nativeDomainEmbedding i)=nodeLeading D i:=by
 unfold leadingOrder nodeLeading
 change (((D.gj 2).map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)=_
 rw[←eq_rootMultiplicity_map (jK).injective]
theorem node_middle_mapped (D:KerD45Data) (bn:D.gj 1≠0) (i:I):
  middleOrder D (nativeDomainEmbedding i)=nodeMiddle D i:=by
 have Mn:Ndom≠0:=fun z=> by have e:=locator_degree;rw[z,natDegree_zero] at e;omega
 have mapNe (t:Fld[X]) (tn:t≠0):planeMap t≠0:=by
  intro z
  exact tn ((IsFractionRing.injective Fld[X] (FractionRing Fld[X])) (by simpa using z))
 have h:=div_ne_zero (mapNe _ bn) (mapNe _ Mn)
 unfold middleOrder nodeMiddle
 change ord (jK (BinaryIRSProfile.domain i)) (J ((D.gj 1).map jK)/J (Ndom.map jK))=_
 rw[←extend_algebraMap jK (D.gj 1),←extend_algebraMap jK Ndom,←map_div₀]
 exact ord_extend jK _ _ h
theorem exterior_middle_eq (D:KerD45Data) (bn:D.gj 1≠0) (x:L) (out:Outside x):
  middleOrder D x=middleExteriorOrder D x:=by
 have unit:=map_locator_at x out
 have mn:Ndom.map jK≠0:=fun z=> unit (by rw[z,eval_zero])
 have bn':=(Polynomial.map_ne_zero_iff (jK).injective).mpr bn
 unfold middleOrder middleExteriorOrder
 rw[ord_fraction _ bn' mn,rootMultiplicity_eq_zero unit,Nat.cast_zero,sub_zero]
end
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6407Table4Common B6407Table4K B6407Table4Common.KerD45Syzygy
open B6407ZeroP0TowerDegrees B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
theorem native_beta_table4B_signed_degree_links {D:KerD45Data} {S:KerD45Syzygy D}
  {p q r:K[X]} (data:NativeFlatBetaData S p q r) (p0:S.P0=0) (m21:S.M21≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let tbl:=mkKerD45KData S p0 m21
  q.natDegree+2*S.D2.natDegree=
   5*((S.p.comp (X^2)).natDegree/2)+tbl.K1.natDegree+tbl.Lam1.natDegree ∧
  spatialDegree data.rootK+2097152=
   ((S.p.comp (X^2)).natDegree/2:ℕ)+tbl.Lam1.natDegree+tbl.M0s.natDegree:=by
 let tbl:=mkKerD45KData S p0 m21
 refine ⟨natDegree_q tbl q qn q2,?_⟩
 have d:=data.degree_rootK_Q2 p2 q2 r2
 have f:=congrArg natDegree tbl.hQ2_fac
 rw[natDegree_pow,natDegree_mul tbl.hLam1_ne tbl.hM0s_ne] at f
 have δ:=natDegree_comp_X_sq S.p
 change spatialDegree data.rootK+2097152=
  ((S.p.comp (X^2)).natDegree/2:ℕ)+tbl.Lam1.natDegree+tbl.M0s.natDegree
 omega
end
section
open Polynomial B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
theorem native_beta_exact_level_data {D:KerD45Data} {S:KerD45Syzygy D}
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
  obtain ⟨da,ea⟩:=(derivative_mul_zero_iff_coprime cop).mp z
  obtain ⟨d₁,dR⟩:=(derivative_eq_zero_iff_sq _).mp da
  obtain ⟨e₁,eR⟩:=(derivative_eq_zero_iff_sq _).mp ea
  have next:Level (j+1):=by
   refine ⟨d₁,e₁,?_,?_⟩
   ·rw[df,dR,←pow_mul,pow_succ,Nat.mul_comm 2]
   ·rw[ef,eR,←pow_mul,pow_succ,Nat.mul_comm 2]
  have impossible:j+1≤ j:=Nat.le_findGreatest (bound _ next) next
  omega
 have source:data.source=Ndom*e₀^(2^(j+3))+d₀^(2^(j+3)):=by
  rw[data.source_form,df,ef,←pow_mul,←pow_mul,pow_add]<;>rfl
 obtain ⟨low,high,lo,hi,linear,split⟩:=native_locator_power_split (j+3) (by omega)
 have cap:=beta_level_derivative_cap (j+3) Ndom low high d₀ e₀ data.source ⟨lo,hi⟩ en linear split source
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
 have budget:=beta_level_zero_excess_root_budget (d₀.map f) (e₀.map f) (nz _ dn) (nz _ en)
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
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 2700000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "jK" => algebraMap Fld L
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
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
theorem native_root_level_exists (data:NativeFlatBetaData S p q r):Nonempty (NativeRootLevel data):=by
 obtain ⟨j,d0,e0,bound,dn,en,red,ds,es,df,cap,rc,rm⟩:=native_beta_exact_level_data data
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
theorem order_divides (x:L):(F.order:ℤ)∣tauOrder data x:=
 ⟨(F.d0.map jK).rootMultiplicity x,F.root_order x⟩
theorem root_sum_excess:
  (∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1))=
   (F.d0.natDegree:ℚ)-(betaRoots data).card:=by
 have gd:(data.d.natDegree:ℤ)=(F.order:ℤ)*F.d0.natDegree:=by
  have df:=F.numerator
  rw[df,natDegree_pow]
  simp only[order,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 have g:=congrArg (fun n:ℤ=>(n:ℚ)) (tau_exact_degree data)
 have gdq:=congrArg (fun n:ℤ=>(n:ℚ)) gd
 push_cast at g gdq
 have no:(F.order:ℚ)≠0:=by exact_mod_cast Nat.ne_of_gt F.order_pos
 rw[Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_const,nsmul_eq_mul,mul_one,g,gdq]
 field_simp
theorem derivative_excess_budget:
  (∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1))≤
   (data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ)):=by
 rw[F.root_sum_excess]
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
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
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
def betaNodeIndicator (k:ℕ):ℤ:=
 if k=0 then 13 else if k=1 then 8 else if k=3 then -10 else 0
def betaD (a ρ τ:ℤ):ℤ:=8*a+20*ρ-8*τ
def betaNodeL (k:ℕ) (a ρ τ:ℤ):ℤ:=betaD a ρ τ+betaNodeIndicator k
end
section
def jointIndicator42 (k:ℕ):ℤ:=
 if k=0 then 7417000 else if k=1 then 3694412 else if k=3 then -3738644 else 0
def penalty47 (k:ℕ) (a:ℤ):=if k=2∧1≤ a then (25948:ℤ) else 0
theorem node_polar48 {k:ℕ} {a H ρ τ y θ γ m:ℤ}
  (B:BetaNodeOrders k a H ρ τ y θ γ m):
  (τ=0∧a≤ betaD a ρ τ+betaNodePoleAllowance k) ∨
  (0<τ∧(a≤ betaD a ρ τ∨4*a≤ betaD a ρ τ+4*H+16-4*betaWronskianConstant k)):=by
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_order
 have hh:=B.middle_lower
 unfold betaD
 by_cases z:τ=0
 ·have off:=B.off_numerator_pole z
  left;refine ⟨z,?_⟩
  unfold betaNodePoleAllowance at *
  split_ifs at *<;>omega
 have hm:=B.middle_wronskian_contact
 have hw:=B.wronskian_order
 have hy:y=1:=B.source_order.trans (ite_eq_left (by omega))
 have alt:=B.third_term_alternative
 unfold betaContactConstant betaWronskianConstant at *
 split_ifs at *<;>omega
theorem ext_polar48 {a H ρ τ y θ γ m:ℤ} (B:BetaExteriorOrders a H ρ τ y θ γ m):
  a≤ betaD a ρ τ+3*y∨4*a≤ betaD a ρ τ+4*H:=by
 have hh:=B.middle_nonnegative
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_nonnegative
 have hy:=B.source_order
 have hw:=B.wronskian_order
 have hc:=B.middle_wronskian_contact
 unfold betaD
 rcases B.minimum_alternative with h|h|h<;>omega
theorem k2_order42 {a H ρ τ y θ γ m:ℤ}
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
 norm_num[betaContactConstant,betaWronskianConstant] at hc hp hmin
 unfold betaD at hard
 rcases hmin with h|h|h<;>omega
theorem k1_limit42 {a H ρ τ y θ γ m:ℤ}
  (B:BetaNodeOrders 1 a H ρ τ y θ γ m) (hard:betaD a ρ τ = -8):
  0<τ∧m≤2*τ-ρ-1:=by
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_order
 have hγ:=B.determinant_order
 have hp:=B.plane_pole
 have ho:=B.off_numerator_pole
 norm_num[betaContactConstant,betaNodePoleAllowance] at hp ho
 unfold betaD at hard
 by_cases z:τ=0
 ·have:=ho z (by omega)
  omega
 omega
theorem ext_order42 {a H ρ τ y θ γ m:ℤ}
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
theorem zero_two47 {a H ρ τ y θ γ m:ℤ} (B:BetaNodeOrders 2 a H ρ τ y θ γ m)
  (hard:betaD a ρ τ=0) (nt: ¬ 0<τ):a=0:=by
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_order
 have hp:=B.off_numerator_pole
 norm_num[betaNodePoleAllowance] at hp
 unfold betaD at hard
 by_contra n
 have h:=hp (by omega) (by omega)
 omega
theorem first_contact49 {a H ρ τ y θ γ m:ℤ}
  (B:BetaNodeOrders 1 a H ρ τ y θ γ m) (hard:betaD a ρ τ = -4):
  (τ=0→a=7→5≤ H)∧(τ=4→a=1→1≤ H):=by
 have wr:=B.wronskian_order
 have hc:=B.middle_wronskian_contact
 have hm:=B.third_term_alternative
 have hy:=B.source_order
 have hh:=B.middle_lower
 have lp:=B.leading_parity
 have mp:=B.middle_parity
 norm_num[betaContactConstant,betaWronskianConstant] at hc hm
 unfold betaD at hard
 constructor<;>intro t a0<;>split_ifs at hy<;>omega
theorem ext_odd45 {a H ρ τ y θ γ m:ℤ}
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
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
section
open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
end
section
open Polynomial B6401Params B6407NativePlace B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 650000
set_option maxRecDepth 5400
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:Fld[X]}
open scoped Classical
theorem native_positive_at_three (data:NativeFlatBetaData s p q r)
  (G:PlaceInputs D p q r) (i:I) (h:D.k i=3)
  (primitive:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  nodeLeading D i=1∧0< nodeROrder data i:=by
 obtain ⟨gamma,g4,form⟩:=data.rootK_form
 have gn:gamma≠0:=fun z=> locator_structure.2.1 (by rw[←g4,z,zero_pow (by decide)])
 have ge:planeMap (C gamma)≠0:=fun z=> C_ne_zero.mpr gn
  (IsFractionRing.injective Fld[X] E (by simpa [planeMap] using z))
 have e:=beta_order_three_rational_row i h primitive G.middle p q r data.rootK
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
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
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
theorem beta_infinity48 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r):
  ((D.gj 2).natDegree:ℤ)+4*spatialDegree data.R≤(D.W_F:ℤ)-5242874-4 ∨
  3*((D.gj 2).natDegree:ℤ)+8*spatialDegree data.R+data.source.natDegree-
   8*(data.e.natDegree:ℤ)≤3*((D.W_F:ℤ)-5242874)-8:=by
 have nz (P:Fld[X]) (hn:P≠0):planeMap P≠0:=
  fun z=> hn ((IsFractionRing.injective Fld[X] E) (by simpa using z))
 have an:=nz _ D.g2_ne_zero
 have bn:=nz _ G.middle
 have Mn:planeMap Ndom≠0:=nz _ (fun h=> by have hm:=locator_degree;rw[h,natDegree_zero] at hm;omega)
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
  rw[spatialDegree_div n₃ (pow_ne_zero 8 dn),spatialDegree_mul n₂ (pow_ne_zero 4 data.R_ne),
   spatialDegree_mul n₁ Yn,spatialDegree_mul an (pow_ne_zero 3 Mn),spatialDegree_pow Mn,
   spatialDegree_pow data.R_ne,spatialDegree_pow dn,spatialDegree_algebraMap,spatialDegree_algebraMap,
   spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree]
  push_cast
  omega
 have hB:=D.natDegree_gj_le 1
 have hC:=D.natDegree_gj_le 0
 have wf:=D.hWF_lo
 norm_num[wY] at hB hC wf
 let T:=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2
 have quartic:J=T+planeMap (D.gj 0):=by
  change J=T+_
  rw[data.quartic_value]
  change J=T+(T+J)
  rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have bound:=spatialDegree_add_le (quartic ▸ Jn)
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
  have hn:=spatialDegree_add_le Tz
  rw[spatialDegree_mul an (pow_ne_zero 4 vn),spatialDegree_mul bn (pow_ne_zero 2 vn),
   spatialDegree_pow vn,spatialDegree_pow vn,spatialDegree_algebraMap,spatialDegree_algebraMap] at hn
  have hq:=data.degree_wronskian
  have hc:=data.degree_coefficient_source G.middle
  have hr:=congrArg spatialDegree data.centre
  rw[spatialDegree_mul (nz _ G.qNonzero) (pow_ne_zero 2 vn),spatialDegree_pow vn,
   spatialDegree_algebraMap,spatialDegree_algebraMap] at hr
  have hd:=natDegree_derivative_le (D.gj 1*D.gj 0)
  rw[←G.rSquare,natDegree_pow] at hd
  have boundR:=hd.trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  norm_num only [Nat.cast_ofNat] at hn hr
  rcases le_max_iff.mp (hT.trans hn) with leftA | rightB
  ·left;omega
  ·right;omega
 ·left;omega
