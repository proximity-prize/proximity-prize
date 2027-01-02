import ProximityPrize.SubmissionBinaryLower.BetaKOne42
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
open ubQ
open scoped Classical BigOperators
structure nsq where
 order:ℤ
 amX:ℤ
 leading:ℤ
 middle:ℤ
def mKm(j:Fin 5)(a H ρ m:ℤ):Prop:=
 match j.val with
 | 0=>a=2/\H=2/\ρ=0/\m=4
 | 1=>a=1/\H=1/\ρ=1/\m=3
 | 2=>a=0/\H=0/\ρ=2/\m=2
 | 3=>a=4/\H=0/\ρ=0/\m=4
 | _=>6<=a+H+2*ρ
section Ra
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl lY
open Fl
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "emb" => algebraMap Fld L
local notation "I" => BinaryIRSProfile.Index
structure aJM (D:kA)(p q r:Fld[X]):Prop where
 middle:D.gj 1≠0
 qNonzero:q≠0
 pSquare:p^2=(D.gj 2*D.gj 0).derivative
 qSquare:q^2=(D.gj 2*D.gj 1).derivative
 rSquare:r^2=(D.gj 1*D.gj 0).derivative
abbrev aG5(x:L):=
 ∀ i:BinaryIRSProfile.Index,emb (BinaryIRSProfile.domain i)≠x
noncomputable def ajn (D:kA)(x:L):ℤ:=
 ((D.gj 2).map emb).rootMultiplicity x
noncomputable def u2P (D:kA)(x:L):ℤ:=
 ((D.gj 1).map emb).rootMultiplicity x
noncomputable def axB {D:kA}{S:pX D}{p q r:Fld[X]}
 (data:alJ S p q r)(x:L):ℤ:=ord x (extend emb data.R)
structure nqV {D:kA}{S:pX D}{p q r:Fld[X]}
  (data:alJ S p q r)(GA:Finset L) where
 tag:L->Fin 5
 OY:L->ℤ
 fits: ∀ x∈GA,mKm (tag x) (ajn D x) (u2P D x)
  (axB data x) (OY x)
noncomputable def cbW (D:kA)(i:I):ℤ:=
 ord (BinaryIRSProfile.domain i) (ji (D.gj 1)/ji jF)
end Ra
end ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
open Polynomial ubl ubQ lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def ctM {D:kA}{S:pX D}{p q r:Fld[X]}
  (data:alJ S p q r)(i:I):ℤ:=
 ord (BinaryIRSProfile.domain i) data.R
noncomputable def byG (D:kA)(i:I):ℤ:=
 (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)
noncomputable def cTO {D:kA}{S:pX D}{p q r:Fld[X]}
  (data:alJ S p q r)(i:I):ℤ:=
 data.d.rootMultiplicity (BinaryIRSProfile.domain i)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
open Polynomial ubQ lY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure nre where
 tau:ℤ
 count:ℤ
 leading:ℤ
 middle:ℤ
 planePole:ℤ
 axB:ℤ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
end
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open lY ubQ Fl
open scoped Classical BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2500000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "emb" => algebraMap Fld L
def lNT(c:Fin 3)(a H b tau m:ℤ):Prop:=
 match c.val with
 | 0=>2*tau<=m+b
 | 1=>8*tau+H<=2*m+4*b+a
 | _=>8*tau<=4*b+a
noncomputable def agn {D:kA}{S:pX D}{p q r:Fld[X]}
  (data:alJ S p q r)(x:L):ℤ:=
 (data.d.map emb).rootMultiplicity x
structure nqM {D:kA}{S:pX D}{p q r:Fld[X]}
  (data:alJ S p q r)(GA:Finset L) where
 tag:L->Fin 3
 m:L->ℤ
 positive: ∀ x∈GA,0< agn data x
 shape: ∀ x∈GA,
  let a:=ajn D x
  let H:=u2P D x
  let r:=axB data x
  let t:=agn data x
  0<=a/\0<=H/\0<=m x/\0<=a+2*r/\m x<=2*(a+2*r)/\5*m x<=a+H+8*t /\
   lNT (tag x) a H r t (m x)
structure nqQ where
 tau:ℤ
 count:ℤ
 leading:ℤ
 middle:ℤ
 planePole:ℤ
 axB:ℤ
end BetaKernel.aBJ
namespace ubQ
open Polynomial lY lY.kA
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
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
open Polynomial ubl lY ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 3200000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L
variable {D:kA}{S:pX D}{p q r:Fld[X]}
noncomputable def a5p (data:alJ S p q r):Finset L:=
 (data.d.map j).roots.toFinset
lemma egQ(data:alJ S p q r)(x:L):
  x∈a5p data↔0< agn data x:=by
 have a:=(Polynomial.map_ne_zero_iff (j).injective).mpr data.d_ne
 unfold a5p agn
 rw[Multiset.mem_toFinset,mem_roots a,<-rootMultiplicity_pos a]
 exact_mod_cast (Iff.rfl:(0<(data.d.map j).rootMultiplicity x)↔_)
lemma b9T(data:alJ S p q r)(i:I):
  agn data (uh4 i)=cTO data i:=by
 unfold agn cTO
 rw[show uh4 i=j (BinaryIRSProfile.domain i) from rfl]
 rw[<-eq_rootMultiplicity_map (j).injective]
lemma cNk(data:alJ S p q r)(i:I):
  axB data (uh4 i)=ctM data i:=by
 exact aWQ j _ _ data.am0
end ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
open Polynomial ubQ lY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2600000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L
variable {D:kA}{S:pX D}{p q r:Fld[X]}
structure nrz where
 count:ℤ
 leading:ℤ
 middle:ℤ
 OY:ℤ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
end
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
open Polynomial ubl lY ubQ Fl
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
variable {D:kA}{S:pX D}{p q r:Fld[X]}
noncomputable def u90 (data:alJ S p q r):ℤ:=
 jO (Hj (St D)/(ji data.e)^4)
noncomputable def aOT (D:kA)(x:L):ℤ:=
 ord x (J ((D.gj 1).map j)/J (jF.map j))
noncomputable def amX (data:alJ S p q r)(x:L):ℤ:=
 (data.source.map j).rootMultiplicity x
lemma hSP(data:alJ S p q r):
  ∑ x∈a5p data,agn data x=(data.d.natDegree:ℤ):=by
 have h:=(l5j data).2.2.2
 simp only[agn,<-Nat.cast_sum,a5p,h]
end
section
open Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3300000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
local notation "J" => algebraMap L[X] (FractionRing L[X])
variable {D:kA}{S:pX D}{p q r:Fld[X]}
lemma b93(D:kA)(i:I):
  ajn D (uh4 i)=byG D i:=by
 unfold ajn byG
 change (((D.gj 2).map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)=_
 rw[<-eq_rootMultiplicity_map (jK).injective]
lemma caa(D:kA)(c:D.gj 1≠0)(i:I):
  aOT D (uh4 i)=cbW D i:=by
 have b:jF≠0:=fun z=>by have e:=UZ;rw[z,natDegree_zero] at e;omega
 have a (t:Fld[X])(tn:t≠0):ji t≠0:=by
  intro z
  exact tn ((IsFractionRing.injective Fld[X] (FractionRing Fld[X])) (by simpa using z))
 have h:=div_ne_zero (a _ c) (a _ b)
 unfold aOT cbW
 change ord (jK (BinaryIRSProfile.domain i)) (J ((D.gj 1).map jK)/J (jF.map jK))=_
 rw[<-extend_algebraMap jK (D.gj 1),<-extend_algebraMap jK jF,<-map_div₀]
 exact aWQ jK _ _ h
lemma cNg(D:kA)(d:D.gj 1≠0)(x:L)(c:aG5 x):
  aOT D x=u2P D x:=by
 have a:=u0m x c
 have e:jF.map jK≠0:=fun z=>a (by rw[z,eval_zero])
 have b:=(Polynomial.map_ne_zero_iff (jK).injective).mpr d
 unfold aOT u2P
 rw[uo4 _ b e,rootMultiplicity_eq_zero a,Nat.cast_zero,sub_zero]
end
end BetaKernel.aBJ
namespace ubQ
section
open Polynomial lY u1R lY.pX
open ecM Hv Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
lemma l5k{D:kA}{S:pX D}
  {p q r:K[X]}(data:alJ S p q r)(p0:S.P0=0)(b:S.M21≠0)(e:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(c:q^2=(D.gj 2*D.gj 1).derivative)
  (g:r^2=(D.gj 1*D.gj 0).derivative):
  let a:=cLH S p0 b
  q.natDegree+2*S.D2.natDegree=
   5*((S.p.comp (X^2)).natDegree/2)+a.K1.natDegree+a.Lam1.natDegree /\
  jO data.rootK+2097152=
   ((S.p.comp (X^2)).natDegree/2:ℕ)+a.Lam1.natDegree+a.M0s.natDegree:=by
 let a:=cLH S p0 b
 refine⟨l4Q a q e c,?_⟩
 have d:=data.lu0 p2 c g
 have f:=congrArg natDegree a.hQ2_fac
 rw[natDegree_pow,natDegree_mul a.hLam1_ne a.hM0s_ne] at f
 have δ:=ujX S.p
 change jO data.rootK+2097152=
  ((S.p.comp (X^2)).natDegree/2:ℕ)+a.Lam1.natDegree+a.M0s.natDegree
 omega
end
section
open Polynomial lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
lemma l5f{D:kA}{S:pX D}
  {p q r:K[X]}(data:alJ S p q r):
  let f:=algebraMap K (AlgebraicClosure K)
  ∃ j:ℕ,∃ d₀ e₀:K[X],j<=18/\d₀≠0/\e₀≠0/\IsCoprime d₀ e₀ /\
   data.d=d₀^(2^j)/\data.e=e₀^(2^j)/\(d₀*e₀).derivative≠0 /\
   (d₀*e₀).derivative.natDegree<=e₀.natDegree+data.source.natDegree/(2^(j+3)) /\
   d₀.natDegree<=(data.d.map f).roots.toFinset.card+(d₀*e₀).derivative.natDegree /\
   ∀ x:AlgebraicClosure K,((data.d.map f).rootMultiplicity x)=2^j*((d₀.map f).rootMultiplicity x):=by
 dsimp only
 let a (j:ℕ):Prop:= ∃ d e:K[X],data.d=d^(2^j)/\data.e=e^(2^j)
 have g:a 0:=⟨data.d,data.e,by simp⟩
 have s (j:ℕ)(h:a j):j<=18:=by
  obtain⟨d,e,df,ef⟩:=h
  have N:=data.degree_d
  rw[df,ef,natDegree_pow,natDegree_pow] at N
  have k:2^j∣(2^j)*d.natDegree:=dvd_mul_right _ _
  have w:2^j∣(2^j)*e.natDegree:=dvd_mul_right _ _
  have A:=Nat.dvd_sub k w
  rw[show (2:ℕ)^j*d.natDegree-(2:ℕ)^j*e.natDegree=262144 by omega] at A
  have P:(2:ℕ)^j<=2^18:=Nat.le_of_dvd (by decide:0<262144) A
  by_contra! y
  exact(not_le_of_gt (pow_lt_pow_right₀ (by decide:(1:ℕ)<2) y)) P
 let j:=Nat.findGreatest a 18
 have O:j<=18:=Nat.findGreatest_le _
 obtain⟨d₀,e₀,df,ef⟩:a j:=Nat.findGreatest_spec (by decide:0<=18) g
 have l:0<(2:ℕ)^j:=by positivity
 have v:d₀≠0:=fun z=>data.d_ne (by rw[df,z,zero_pow (Nat.ne_of_gt l)])
 have G:e₀≠0:=fun z=>data.e_ne (by rw[ef,z,zero_pow (Nat.ne_of_gt l)])
 have H:d₀∣data.d:=by rw[df];simpa only[pow_one] using (pow_dvd_pow d₀ l)
 have M:e₀∣data.e:=by rw[ef];simpa only[pow_one] using (pow_dvd_pow e₀ l)
 have u:=(data.coprime.of_isCoprime_of_dvd_left H).of_isCoprime_of_dvd_right M
 have m:(d₀*e₀).derivative≠0:=by
  intro z
  obtain⟨da,ea⟩:=(hIx u).mp z
  obtain⟨d₁,dR⟩:=(uiP _).mp da
  obtain⟨k,eR⟩:=(uiP _).mp ea
  have next:a (j+1):=by
   refine⟨d₁,k,?_,?_⟩
   ·rw[df,dR,<-pow_mul,pow_succ,Nat.mul_comm 2]
   ·rw[ef,eR,<-pow_mul,pow_succ,Nat.mul_comm 2]
  have o:j+1<=j:=Nat.le_findGreatest (s _ next) next
  omega
 have source:data.source=jF*e₀^(2^(j+3))+d₀^(2^(j+3)):=by
  rw[data.source_form,df,ef,<-pow_mul,<-pow_mul,pow_add]<;>rfl
 obtain⟨low,high,lo,hi,linear,split⟩:=usP (j+3) oQ
 have B:=edX (j+3) jF low high d₀ e₀ data.source ⟨lo,hi⟩ G linear split source
 let f:=algebraMap K (AlgebraicClosure K)
 have t (p:K[X])(pn:p≠0):p.map f≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr pn
 have b:((d₀.map f)*(e₀.map f)).derivative=((d₀*e₀).derivative).map f:=by
  rw[<-Polynomial.map_mul,derivative_map]
 have roots:(d₀.map f).roots.toFinset=(data.d.map f).roots.toFinset:=by
  ext x
  rw[Multiset.mem_toFinset,Multiset.mem_toFinset,mem_roots (t _ v),mem_roots (t _ data.d_ne)]
  change (d₀.map f).eval x=0↔(data.d.map f).eval x=0
  rw[df,Polynomial.map_pow,eval_pow]
  constructor
  ·intro z
   rw[z,zero_pow (Nat.ne_of_gt l)]
  ·intro z
   by_contra h
   exact pow_ne_zero _ h z
 have c:=liU (d₀.map f) (e₀.map f) (t _ v) (t _ G)
  (by rw[b];exact t _ m)
 rw[b,roots,natDegree_map_eq_of_injective f.injective,natDegree_map_eq_of_injective f.injective] at c
 refine⟨j,d₀,e₀,O,v,G,u,df,ef,m,B,c,?_⟩
 intro x
 change ((data.d.map f).rootMultiplicity x)=2^j*((d₀.map f).rootMultiplicity x)
 rw[df,Polynomial.map_pow]
 generalize 2^j=n
 induction n with
 | zero=>rw[pow_zero,<-map_one (C:AlgebraicClosure K→+*(AlgebraicClosure K)[X]),rootMultiplicity_C,zero_mul]
 | succ i ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero i (t _ v)) (t _ v)),ih,Nat.succ_mul]
end
end ubQ
namespace BetaKernel.aBJ
open Polynomial ubQ lY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 2700000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "jK" => algebraMap Fld L
variable {D:kA}{S:pX D}{p q r:Fld[X]}
structure aqF (data:alJ S p q r) where
 j:ℕ
 d0:Fld[X]
 e0:Fld[X]
 level_bound:j<=18
 d_nonzero:d0≠0
 e_nonzero:e0≠0
 reduced:IsCoprime d0 e0
 bmp:data.d=d0^(2^j)
 denominator:data.e=e0^(2^j)
 derivative_nonzero:(d0*e0).derivative≠0
 derivative_cap:(d0*e0).derivative.natDegree<=e0.natDegree+data.source.natDegree/(2^(j+3))
 root_budget:d0.natDegree<=(a5p data).card+(d0*e0).derivative.natDegree
 multiplicity: ∀ x:L,(data.d.map jK).rootMultiplicity x=2^j*((d0.map jK).rootMultiplicity x)
lemma l57(data:alJ S p q r):Nonempty (aqF data):=by
 obtain⟨j,d0,e0,bound,dn,en,red,ds,es,df,cap,rc,rm⟩:=l5f data
 exact⟨⟨j,d0,e0,bound,dn,en,red,ds,es,df,cap,rc,rm⟩⟩
namespace aqF
variable {data:alJ S p q r}(F:aqF data)
def order:ℕ:=2^F.j
lemma bZK:0< F.order:=by unfold order;positivity
lemma epM(x:L):
  agn data x=(F.order:ℤ)*((F.d0.map jK).rootMultiplicity x:ℤ):=by
 have e:=F.multiplicity x
 unfold agn order
 exact_mod_cast e
lemma u45(x:L):(F.order:ℤ)∣agn data x:=
 ⟨(F.d0.map jK).rootMultiplicity x,F.epM x⟩
lemma mlf:
  (∑ x∈a5p data,((agn data x:ℚ)/(F.order:ℚ)-1))=
   (F.d0.natDegree:ℚ)-(a5p data).card:=by
 have c:(data.d.natDegree:ℤ)=(F.order:ℤ)*F.d0.natDegree:=by
  have b:=F.bmp
  rw[b,natDegree_pow]
  simp only[order,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 have g:=congrArg (fun n:ℤ=>(n:ℚ)) (hSP data)
 have a:=congrArg (fun n:ℤ=>(n:ℚ)) c
 push_cast at g a
 have e:(F.order:ℚ)≠0:=by exact_mod_cast Nat.ne_of_gt F.bZK
 rw[Finset.sum_sub_distrib,<-Finset.sum_div,Finset.sum_const,nsmul_eq_mul,mul_one,g,a]
 field_simp
lemma lvg:
  (∑ x∈a5p data,((agn data x:ℚ)/(F.order:ℚ)-1))<=
   (data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ)):=by
 rw[F.mlf]
 have c:=F.derivative_cap
 have d:=F.root_budget
 have a:((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)<=
   (data.source.natDegree:ℚ)/(8*(F.order:ℚ)):=by
  have m:(0:ℚ)<(F.order:ℚ):=by exact_mod_cast F.bZK
  have n:(0:ℚ)<8*(F.order:ℚ):=mul_pos (by norm_num) m
  apply(le_div_iff₀ n).2
  have w:=Nat.div_mul_le_self data.source.natDegree (2^(F.j+3))
  have f:(2^(F.j+3):ℕ)=8*F.order:=by unfold order;rw[pow_add];ring
  have l:((2^(F.j+3):ℕ):ℚ)=8*(F.order:ℚ):=by exact_mod_cast f
  have o:((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)*
    ((2^(F.j+3):ℕ):ℚ)<=data.source.natDegree:=by exact_mod_cast w
  simpa only[l] using o
 have b:data.e.natDegree=F.order*F.e0.natDegree:=by
  rw[F.denominator,natDegree_pow,order]
 have k:(data.e.natDegree:ℚ)/(F.order:ℚ)=F.e0.natDegree:=by
  rw[b,Nat.cast_mul]
  field_simp[show (F.order:ℚ)≠0 by exact_mod_cast Nat.ne_of_gt F.bZK]
 have h:(F.d0.natDegree:ℚ)<=(a5p data).card+(F.d0*F.e0).derivative.natDegree:=by exact_mod_cast d
 have g:((F.d0*F.e0).derivative.natDegree:ℚ)<=F.e0.natDegree+
   ((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ):=by exact_mod_cast c
 linarith only[a,k,h,g]
end aqF
end BetaKernel.aBJ
namespace ufn
open Polynomial ubl lY lY.kA u1R
open ubQ Fl Hv VE
open ujA sY
open BetaKernel.aBJ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L
section
def u6J(k:ℕ):ℤ:=
 if k=0 then 13 else if k=1 then 8 else if k=3 then -10 else 0
def arb(a ρ τ:ℤ):ℤ:=8*a+20*ρ-8*τ
def bmj(k:ℕ)(a ρ τ:ℤ):ℤ:=arb a ρ τ+u6J k
end
section
lemma l6H{k:ℕ}{a H ρ τ y θ γ m:ℤ}
  (B:aOI k a H ρ τ y θ γ m):
  (τ=0/\a<=arb a ρ τ+uqe k) \/
  (0<τ/\(a<=arb a ρ τ\/4*a<=arb a ρ τ+4*H+16-4*uhx k)):=by
 have d:=B.leading_nonnegative
 have g:=B.numerator_order
 have e:=B.middle_lower
 unfold arb
 by_cases z:τ=0
 ·have c:=B.off_numerator_pole z
  left;refine⟨z,?_⟩
  unfold uqe at *
  split_ifs at *<;>omega
 have f:=B.middle_wronskian_contact
 have h:=B.wronskian_order
 have l:y=1:=B.source_order.trans (ite_eq_left oQ)
 have b:=B.caK
 unfold ufX uhx at *
 split_ifs at *<;>omega
lemma fqW{a H ρ τ y θ γ m:ℤ}(B:bg4 a H ρ τ y θ γ m):
  a<=arb a ρ τ+3*y\/4*a<=arb a ρ τ+4*H:=by
 have d:=B.middle_nonnegative
 have b:=B.leading_nonnegative
 have e:=B.numerator_nonnegative
 have g:=B.source_order
 have f:=B.wronskian_order
 have c:=B.middle_wronskian_contact
 unfold arb
 rcases B.minimum_alternative with h|h|h<;>omega
lemma fts{a H ρ τ y θ γ m:ℤ}
  (B:aOI 2 a H ρ τ y θ γ m)
  (c:arb a ρ τ=0)(d:0<τ):
  a+1<=H/\m<=2*τ-ρ-1:=by
 have k:=B.leading_nonnegative
 have e:=B.middle_high (by decide)
 have f:=B.middle_wronskian_contact
 have n:=B.wronskian_order
 have l:=B.determinant_order
 have g:=B.plane_pole
 have b:=B.caK
 have o:y=1:=B.source_order.trans (ite_eq_left d)
 norm_num[ufX,uhx] at f g b
 unfold arb at c
 rcases b with h|h|h<;>omega
lemma lZy{a H ρ τ y θ γ m:ℤ}
  (B:aOI 1 a H ρ τ y θ γ m)(b:arb a ρ τ= -8):
  0<τ/\m<=2*τ-ρ-1:=by
 have f:=B.leading_nonnegative
 have g:=B.numerator_order
 have e:=B.determinant_order
 have d:=B.plane_pole
 have c:=B.off_numerator_pole
 norm_num[ufX,uqe] at d c
 unfold arb at b
 by_cases z:τ=0
 ·have:=c z oQ
  omega
 omega
lemma lMS{a H ρ τ y θ γ m:ℤ}
  (B:bg4 a H ρ τ y θ γ m)(b:arb a ρ τ=0)
  (d:0<τ):a<=H/\(8∣τ->a%2=1->23<=a):=by
 have f:=B.leading_nonnegative
 have e:=B.middle_nonnegative
 have g:=B.middle_wronskian_contact
 have o:=B.wronskian_order
 have k:=B.determinant_order
 have n:=B.plane_pole
 have p:=B.source_unit_at_denominator_root d
 unfold arb at b
 have l:2*τ-ρ<=m:=by rcases B.minimum_alternative with h|h|h<;>omega
 have c:=B.leading_parity
 by_cases h:a< m
 ·have:=c h
  omega
 omega
lemma mgn{a H ρ τ y θ γ m:ℤ}(B:aOI 2 a H ρ τ y θ γ m)
  (b:arb a ρ τ=0)(f: ¬ 0<τ):a=0:=by
 have d:=B.leading_nonnegative
 have e:=B.numerator_order
 have c:=B.off_numerator_pole
 norm_num[uqe] at c
 unfold arb at b
 by_contra n
 have h:=c oQ oQ
 omega
lemma lPd{a H ρ τ y θ γ m:ℤ}
  (B:aOI 1 a H ρ τ y θ γ m)(b:arb a ρ τ= -4):
  (τ=0->a=7->5<=H)/\(τ=4->a=1->1<=H):=by
 have k:=B.wronskian_order
 have c:=B.middle_wronskian_contact
 have d:=B.caK
 have e:=B.source_order
 have g:=B.middle_lower
 have h:=B.leading_parity
 have mp:=B.middle_parity
 norm_num[ufX,uhx] at c d
 unfold arb at b
 constructor<;>intro t f<;>split_ifs at e<;>omega
lemma lMR{a H ρ τ y θ γ m:ℤ}
  (B:bg4 a H ρ τ y θ γ m)(b:arb a ρ τ=0)
  (c:0<τ)(e:a%2=1):8*τ<=3*a/\a<=H:=by
 have f:=B.leading_nonnegative
 have d:=B.middle_nonnegative
 have g:=B.middle_wronskian_contact
 have o:=B.wronskian_order
 have k:=B.determinant_order
 have n:=B.plane_pole
 have p:=B.source_unit_at_denominator_root c
 unfold arb at b
 have l:2*τ-ρ<=m:=by rcases B.minimum_alternative with h|h|h<;>omega
 by_cases h:a< m
 ·have:=B.leading_parity h
  omega
 omega
end
end ufn
namespace BetaKernel.aBJ
section
open Polynomial ubQ lY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
variable {D:kA}{S:pX D}{p q r:Fld[X]}
end
section
open Polynomial ubl ubQ lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 650000
set_option maxRecDepth 5400
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
variable {D:kA}{s:pX D}{p q r:Fld[X]}
open scoped Classical
lemma l5Z(data:alJ s p q r)
  (G:aJM D p q r)(i:I)(h:D.k i=3)
  (b:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  byG D i=1/\0< ctM data i:=by
 obtain⟨gamma,g4,form⟩:=data.rootK_form
 have d:gamma≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
 have c:ji (C gamma)≠0:=fun z=>C_ne_zero.mpr d
  (IsFractionRing.injective Fld[X] E (by simpa [ji] using z))
 have e:=liV i h b G.middle p q r data.rootK
  (ji (C gamma)*data.R) data.rootK_ne (mul_ne_zero c data.am0)
  G.pSquare G.qSquare G.rSquare data.determinant form
 obtain⟨a,_,rho⟩:=e
 change 0< ord (BinaryIRSProfile.domain i) (ji (C gamma)*data.R) at rho
 rw[sC _ c data.am0,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero,zero_add] at rho
 rw[ord_algebraMap] at a
 exact⟨a,rho⟩
end
end ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
end
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ubl lY lY.kA u1R
open ubQ Fl Hv VE
open ujA sY
open BetaKernel.aBJ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L
attribute [local irreducible] jF
lemma dr8{D:kA}{S:pX D}{p q r:Fld[X]}
  (data:alJ S p q r)(G:aJM D p q r):
  ((D.gj 2).natDegree:ℤ)+4*jO data.R<=(D.W_F:ℤ)-5242874-4 \/
  3*((D.gj 2).natDegree:ℤ)+8*jO data.R+data.source.natDegree-
   8*(data.e.natDegree:ℤ)<=3*((D.W_F:ℤ)-5242874)-8:=by
 have k (P:Fld[X])(m:P≠0):ji P≠0:=
  fun z=>m ((IsFractionRing.injective Fld[X] E) (by simpa using z))
 have u:=k _ D.GV
 have C:=k _ G.middle
 have s:ji jF≠0:=k _ (fun h=>by have Q:=UZ;rw[h,natDegree_zero] at Q;omega)
 have V:=data.degree_source
 have x:ji data.source≠0:=k _ (fun h=>by rw[h,natDegree_zero] at V;omega)
 have v:=k _ data.d_ne
 have W:=data.degree_d
 let J:=ji (D.gj 2)*(ji jF)^3*ji data.source*data.R^4/(ji data.d)^8
 have c:=mul_ne_zero u (pow_ne_zero 3 s)
 have f:=mul_ne_zero c x
 have g:=mul_ne_zero f (pow_ne_zero 4 data.am0)
 have B:J≠0:=div_ne_zero g (pow_ne_zero 8 v)
 have F:jO J=((D.gj 2).natDegree:ℤ)+4194304+data.source.natDegree +
   4*jO data.R-8*data.e.natDegree:=by
  unfold J
  rw[ufz g (pow_ne_zero 8 v),EU f (pow_ne_zero 4 data.am0),
   EU c x,EU u (pow_ne_zero 3 s),El s,
   El data.am0,El v,spatialDegree_algebraMap,spatialDegree_algebraMap,
   spatialDegree_algebraMap,spatialDegree_algebraMap,UZ]
  push_cast
  omega
 have H:=D.uh3 1
 have M:=D.uh3 0
 have U:=D.hWF_lo
 norm_num[wY] at H M U
 let T:=ji (D.gj 2)*(Ec S)^4+ji (D.gj 1)*(Ec S)^2
 have a:J=T+ji (D.gj 0):=by
  change J=T+_
  rw[data.quartic_value]
  change J=T+(T+J)
  rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have b:=ukm (a ▸ B)
 rw[<-a,spatialDegree_algebraMap] at b
 rcases le_max_iff.mp b with N | O
 ·by_cases t:T=0
  ·rw[t,zero_add] at a
   have h:=congrArg jO a
   rw[spatialDegree_algebraMap] at h
   left;omega
  have l:Ec S≠0:=by
   intro h
   apply t
   simp[T,h]
  have m:=ukm t
  rw[EU u (pow_ne_zero 4 l),EU C (pow_ne_zero 2 l),
   El l,El l,spatialDegree_algebraMap,spatialDegree_algebraMap] at m
  have i:=data.degree_wronskian
  have O:=data.ek3 G.middle
  have A:=congrArg jO data.centre
  rw[EU (k _ G.qNonzero) (pow_ne_zero 2 l),El l,
   spatialDegree_algebraMap,spatialDegree_algebraMap] at A
  have y:=natDegree_derivative_le (D.gj 1*D.gj 0)
  rw[<-G.rSquare,natDegree_pow] at y
  have n:=y.trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  norm_num only[Nat.cast_ofNat] at m A
  rcases le_max_iff.mp (N.trans m) with w | o
  ·left;omega
  ·right;omega
 ·left;omega
