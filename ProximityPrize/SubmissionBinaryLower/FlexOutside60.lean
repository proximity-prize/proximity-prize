import ProximityPrize.SubmissionBinaryLower.FlexGrid60
set_option Elab.async false
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Outside
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
theorem fee60 {n z:ℝ} (pos:0< n) (ze:z=zFlex60 e)
  (lo:13≤ e) (hi:e≤15) {a b k R S:ℝ} {α V D:ℕ}
  (te:a=b+n*c)
  (rt:S+(c:ℝ)*e+α*4=R+(D:ℝ)*4)
  (bal:D+(3*c+2*v)=2*t+α+V)
  (lv:2*v≤2*t+V)
  (p:6*(z/n)*(b+n*((V:ℝ)/3))≤ S+(V:ℝ)/3*e+3*(z/n)^2*k):
  6*(z/n)*a+recovery60 e*v-R-3*(z/n)^2*k
    ≤(if e=13 then 33 else if e=14 then 182/5 else 40)*(c:ℝ)+18*t:=by
  have n0:n≠0:=ne_of_gt pos
  have h:6*(z/n)*(b+n*((V:ℝ)/3))=6*(z/n)*a-6*z*c+2*z*V:=by
   rw[te];field_simp;ring
  rw[h] at p
  have hd:(D:ℝ)+(3*c+2*v)=2*t+α+V:=by exact_mod_cast bal
  have vl:2*(v:ℝ)≤2*t+V:=by exact_mod_cast lv
  have vn:0≤(V:ℝ):=Nat.cast_nonneg _
  have tp:0≤(t:ℝ):=Nat.cast_nonneg _
  have vp:0≤(v:ℝ):=Nat.cast_nonneg _
  have cp:0≤(c:ℝ):=Nat.cast_nonneg _
  subst z
  interval_cases e <;>norm_num[recovery60,zFlex60] at p rt ⊢ <;>
   linarith only[p,rt,cp,vp,tp,vn,hd,vl]
end
section
theorem billed60 [Fintype I] [Infinite L] {z:ℝ} (pos:0< Fintype.card I)
  (ze:z=zFlex60 e) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+recovery60 e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    ≤(if e=13 then 33 else if e=14 then 182/5 else 40)*(c:ℝ)+18*t:=by
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  have bn:B≠0:=by intro h0;apply rn;rw[h0,resultant_zero_right];simp
  obtain ⟨α,F,fac,pr,av⟩:∃(α:ℕ) (F:L[X][X]),B=C (X^α)*F∧F.map (evalRingHom 0)≠0∧(0<v→α=0):=by
   by_cases pv:0<v
   ·exact ⟨0,B,by simp,vp pv,fun _=>rfl⟩
   obtain ⟨j,U,r,u⟩:=primitiveFactor bn
   exact ⟨j,U,r,u,fun h=>False.elim (pv h)⟩
  subst B
  let V:=3*c+2*v-(2*t+α)
  let D:=2*t+α-(3*c+2*v)
  have bal:D+(3*c+2*v)=2*t+α+V:=by unfold V D;omega
  have lv:2*v≤2*t+V:=by
   unfold V
   by_cases h:0<v
   ·rw[av h];omega
   omega
  have rn0:resultant (C (X^c)*h) F 4 e ≠0:=by
   rw[resultant_C_mul_right] at rn
   exact right_ne_zero_of_mul rn
  have fne:F≠0:=right_ne_zero_of_mul bn
  have fd:F.natDegree≤e:=by
   rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero)) fne,natDegree_C,zero_add] at bd
   exact bd
  have re:Repair h (C (X^D)*F) e P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans fd,(costs rn0 _).1,Or.inl hn,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun h=>by omega⟩
   ·have hne:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero)) hne,natDegree_C,zero_add] at hd
    exact hd
   ·intro pv
    have dz:D=0:=by unfold D;unfold V at pv;omega
    exact ⟨rfl,by simpa [dz] using pr⟩
   intro i
   have pay:X^(3*a i+2*v)∣X^(2*t)*form (C (X^α)*F) e (P i) (Q i):=raw i
   rw[eq,formC,←mul_assoc,←pow_add] at pay
   rw[formC]
   have nn:X^(2*t+α)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
   apply (mul_dvd_mul_iff_left nn).mp
   rw[←pow_add,show 2*t+α+(3*b i+V)=D+(3*(b i+c)+2*v) by omega,pow_add X D,
      mul_left_comm (X^(2*t+α)) (X^D)]
   exact mul_dvd_mul_left _ pay
  have m (i:I):3*b i+V+0*0≤ M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have q:=re.tariff m (fun i=>Nat.zero_le _) 0 (z/n) (by norm_num)
  have cost:(rootMultiplicity 0 (resultant h (C (X^D)*F) 4 e):ℝ)+(c:ℝ)*e+α*4=
   (rootMultiplicity 0 (resultant (C (X^c)*h) (C (X^α)*F) 4 e):ℝ)+(D:ℝ)*4:=by
   have s:rootMultiplicity 0 (resultant (C (X^c)*h) (C (X^α)*F) 4 e)=
      rootMultiplicity 0 (resultant (C (X^c)*h) F 4 e)+α*4:=by
    rw[resultant_C_mul_right,←pow_mul,mul_comm (X^(α*4))]
    simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=α*4) rn0
   have b0:=(costs rn0 D).2
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^D)*F) 4 e)+c*e+α*4=
      rootMultiplicity 0 (resultant (C (X^c)*h) (C (X^α)*F) 4 e)+D*4 by rw[b0,s];ring)
  refine fee60 (n:=n) (b:=∑i,(b i:ℝ)) (by unfold n;exact_mod_cast pos) ze lo hi ?_ cost bal lv ?_
  ·simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,n]
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  exact q
end
end Outside
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
theorem unmarked60 [Fintype I] [Infinite L] {z:ℝ}
  (pos:0< Fintype.card I) (ze:z=zFlex60 e)
  (lo:13≤ e) (hi:e≤15) (x:Option L) (T:L[X])
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
   X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+recovery60 e*varG w G g x-
   varRes w H J e h B x-3*(z/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)
    ≤(if e=13 then 33 else if e=14 then 182/5 else 40)*(c:ℝ)+18*tord T x:=by
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  have pay:=Outside.billed60 (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x) (v:=varG w G g x) (t:=tord T x) pos ze lo hi hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn raw
  exact pay
end Frame
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
include NL in
theorem unsite60 (x:Option L) (hx:¬token D x=1)
  (zero:∀y,x=some y→ marksLow D T y=0):
  ∃c:ℕ,(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ x∧t.excess60 x≤(if t.tier.e=13 then 33 else if t.tier.e=14 then 182/5 else 40)*(c:ℝ)+18*tord (μ T) x:=by
  have tx:token D x=0:=by have:=token_le D x;omega
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p x=fun _=>0:=by
   funext i
   cases x with
   | none=>rfl
   | some y=>simp only[p,wage,zero y rfl,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,fee⟩:=t.frame.unmarked60 n rfl t.tier.low t.tier.high x (μ T) (t.raw NL x) p px
  refine ⟨c,div,?_⟩
  unfold excess60
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[metric,px] at fee
  exact fee
