import ProximityPrize.SubmissionLower.MixCells103_0Row2
import ProximityPrize.SubmissionLower.MixCells103_1Row0
import ProximityPrize.SubmissionLower.MixCells103_1Row1
import ProximityPrize.SubmissionLower.MixCells103_1Row2
import ProximityPrize.SubmissionLower.MixCells103_0Row1
import ProximityPrize.SubmissionLower.Dues
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.quartic
theorem nu52:good1 15 :=Kq
theorem nu53:good1 16 :=Kq
theorem nu54:good1 17 :=Kq
theorem nu55:good1 18 :=Kq
theorem nu56:good1 19 :=Kq
theorem nu57:good1 20 :=Kq
theorem nu58:good1 21 :=Kq
theorem nu59:good1 22 :=Kq
theorem nu6a:good1 23 :=Kq
theorem nu6b:good1 24 :=Kq
theorem nu6c:good1 25 :=Kq
theorem nu6d:good1 26 :=Kq
theorem nu6e:good1 27 :=Kq
theorem nu6f:good1 28 :=Kq
theorem nu6g:good1 29 :=Kq
theorem nu6h:good1 30 :=Kq
theorem nu6i:good1 31 :=Kq
theorem nu6j:good1 32 :=Kq
theorem nu6k:good1 33 :=Kq
end Aster71.Contact.Mix.Quota.quartic
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.quartic
theorem layer1:quartic.size 1=68169973717300∧quartic.bill 1=259577331:=by
 have ht (d:ℕ) (hd:d<34):good1 d:=by
  interval_cases d
  · exact portion_1_0
  · exact portion_1_1
  · exact portion_1_2
  · exact portion_1_3
  · exact portion_1_4
  · exact portion_1_5
  · exact portion_1_6
  · exact portion_1_7
  · exact portion_1_8
  · exact portion_1_9
  · exact portion_1_10
  · exact portion_1_11
  · exact portion_1_12
  · exact portion_1_13
  · exact portion_1_14
  · exact nu52
  · exact nu53
  · exact nu54
  · exact nu55
  · exact nu56
  · exact nu57
  · exact nu58
  · exact nu59
  · exact nu6a
  · exact nu6b
  · exact nu6c
  · exact nu6d
  · exact nu6e
  · exact nu6f
  · exact nu6g
  · exact nu6h
  · exact nu6i
  · exact nu6j
  · exact nu6k
 have hh:=tabulate quartic 1 a1 b1 ht
 rw[hh.1,hh.2]
 decide+kernel
end Aster71.Contact.Mix.Quota.quartic
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.quartic
theorem portion_0_15:good0 15 :=Kq
theorem nu5J:good0 16 :=Kq
theorem nu5K:good0 17 :=Kq
theorem nu5L:good0 18 :=Kq
theorem nu5M:good0 19 :=Kq
theorem nu5N:good0 20 :=Kq
theorem nu5O:good0 21 :=Kq
theorem nu5P:good0 22 :=Kq
theorem nu5Q:good0 23 :=Kq
theorem nu5R:good0 24 :=Kq
theorem nu5S:good0 25 :=Kq
theorem nu5T:good0 26 :=Kq
theorem nu5U:good0 27 :=Kq
theorem nu5V:good0 28 :=Kq
theorem nu5W:good0 29 :=Kq
theorem nu5X:good0 30 :=Kq
theorem nu5Y:good0 31 :=Kq
theorem nu5Z:good0 32 :=Kq
theorem nu50:good0 33 :=Kq
theorem nu51:good0 34 :=Kq
end Aster71.Contact.Mix.Quota.quartic
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixModel
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Quota
variable{T:Quota}{x:Shape}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
abbrev Output(α:k) (m:ℕ):=Form k→Image α m
def record(α:k)(m:ℕ):Stream k →ₗ[k] Output α m:=
 LinearMap.pi fun y=>(project α m).comp (LinearMap.proj y)
def stamp(α:k)(m i:ℕ):Form k →ₗ[k] Output α m:=
 LinearMap.pi fun y=>(project α m).comp (LinearMap.mulLeft k (peak α y^i))
def keys(T:Quota):=(range (T.N+1)).sigma fun i=>
 (T.tiles i).sigma fun x=>range (T.charge i x)
theorem keys_card(T:Quota):T.keys.card= ∑i∈range (T.N+1),T.bill i:=by
 simp[keys,card_sigma,bill]
def col(α:k)(T:Quota)(j: ↥T.keys):=
 let x:=j.val.2.1
 record α T.M (atom α j.val.1 j.val.2.2 (x 0) (x 1) (x 2) (x 3))
def pool(α:k)(T:Quota):Submodule k (Output α T.M):=
 Submodule.span k (Set.range (col α T))
instance finite_pool:Module.Finite k (pool α T):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bound(α:k)(T:Quota):
  finrank k (pool α T)≤ ∑i∈range (T.N+1),T.bill i:=by
 rw[pool,←keys_card,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem raw_tile(α:k)(h:ℕ)(ht:T.Ok i a b c d):
  stamp α T.M i ((unitJet α).raw h a b c d)∈pool α T:=by
 let S:=(pool α T).comap (record α T.M)
 have kill (x:Stream k) (hx:∀y,lineX α^T.M∣x y):x∈S:=by
  change record α T.M x∈pool α T
  have hz:record α T.M x=0:=by
   ext1 y
   exact project_zero.mpr (hx y)
  rw[hz]
  exact Submodule.zero_mem _
 have paid (j h a b c d:ℕ) (ok:T.Ok j a b c d) (hh:h<T.price j a b c d):
   atom α j h a b c d∈S:=by
  have hm:(⟨j,⟨vec a b c d,h⟩⟩:Σ _:ℕ,Σ _:Shape,ℕ)∈T.keys:=
   mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ok.1),
    mem_sigma.mpr ⟨tile.mpr ok,mem_range.mpr hh⟩⟩
  change record α T.M (atom α j h a b c d)∈Submodule.span k (Set.range (col α T))
  exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,hm⟩,rfl⟩)
 exact reduce (h:=h) kill paid ht
theorem raw_times(α:k)(h:ℕ)(ht:T.Ok i a b c d)(P:Polynomial k):
  stamp α T.M i (cc P*(unitJet α).raw h a b c d)∈pool α T:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←inner_smul,map_smul]
  exact Submodule.smul_mem _ _ (raw_tile α h ht)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial j x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
    Q*(unitJet α).raw (h+1) a b c d+α•(Q*(unitJet α).raw h a b c d):=by
   rw[raw_succ,inner_smul,lineX,localX,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_times(α β:k)(ht:T.Ok i a b c d)(P:Polynomial k):
  stamp α T.M i (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   pool α T:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun j hj=> ?_
 have h₀:j≤a:=Nat.le_of_lt_succ (mem_range.mp hj)
 have h₁:T.Ok i j b c d:=by
  have hc₁:=ht.2.2.2.2.2.2.2
  unfold Ok at *
  refine⟨?_,?_,?_,?_,?_,?_,?_,hc₁⟩<;>omega
 have he:=raw_times α 0 h₁ (P*Polynomial.C β^(a-j)*(a.choose j:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at he
 simp only[unitJet,Jet.raw,pow_zero,one_mul] at he
 convert he using 2
 ring
theorem mono_tile(α β:k)(hx:x∈T.tiles i)(P:Polynomial k):
  stamp α T.M i (tube α β (monomial x P))∈pool α T:=by
 rw[mono_eq]
 simp only[map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
 have ht:=shifted_times α β (tile.mp hx) (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change stamp α T.M i (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
def tranche(k:Type)[Field k](T:Quota)(i:ℕ):=
 seriesSpace k (T.tiles i) (fun x=>T.ceiling i-132145*x.degree)
instance finite_tranche:Module.Finite k (tranche k T i):=space_finite
theorem collect_physical:
  tranche k T i≤physical k (T.D-i) (T.W-4*i) (T.H-i) 132145 (T.ceiling i):=by
 intro F hF
 apply series_mem.mpr
 intro x hx
 obtain⟨ha,hb⟩:=series_mem.mp hF x hx
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem collected(α β:k)(hF:F∈tranche k T i):
  stamp α T.M i (tube α β F)∈pool α T:=by
 rw[F.as_sum,map_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>mono_tile α β (series_mem.mp hF x hx).1 _
end Quota
end Aster71.Contact.Mix
end
end PartP16MixModel
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixPick
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:Form k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Quota
variable{T:Quota}
abbrev Inputs(k:Type) [Field k] (T:Quota):=
 ∀i:Fin (T.N+1), ↥(tranche k T i.val)
theorem dimension(k:Type)[Field k](T:Quota):
  finrank k (Inputs k T)= ∑i∈range (T.N+1),T.size i:=by
 letI:∀i:Fin (T.N+1),Module.Free k ↥(tranche k T i.val):=
  fun i=>Module.Free.of_divisionRing k ↥(tranche k T i.val)
 letI:∀i:Fin (T.N+1),Module.Finite k ↥(tranche k T i.val):=fun _=>inferInstance
 unfold Inputs
 rw[Module.finrank_pi_fintype,←Fin.sum_univ_eq_sum_range T.size]
 exact sum_congr rfl fun _ _=>series_dim ..
def send(α β:k)(T:Quota):Inputs k T →ₗ[k] Output α T.M:=
 ∑i:Fin (T.N+1),(stamp α T.M i.val).comp ((transfer α β).comp
   ((tranche k T i.val).subtype.comp (LinearMap.proj i)))
theorem send_val(α β:k)(v:Inputs k T)(y:Form k):
  send α β T v y=project α T.M (∑i:Fin (T.N+1),
   (xx 3+lineX α*y)^i.val*tube α β (v i).val):=by
 rw[send,LinearMap.sum_apply,Finset.sum_apply,map_sum]
 exact sum_congr rfl fun _ _=>rfl
theorem sent(α β:k)(T:Quota):
  (⊤ : Submodule k (Inputs k T)).map (send α β T)≤pool α T:=by
 rintro _ ⟨v,_,rfl⟩
 rw[send,LinearMap.sum_apply]
 exact Submodule.sum_mem _ fun i _=>collected α β (v i).property
theorem sent_bound(α β:k)(T:Quota):
  finrank k ↥((⊤ : Submodule k (Inputs k T)).map (send α β T))≤ ∑i∈range (T.N+1),T.bill i:=
 (Submodule.finrank_mono (sent α β T)).trans (bound _ _)
theorem interpolate{ι:Type} [Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144)
  (surplus:262144*(∑i∈range (T.N+1),T.bill i) < ∑i∈range (T.N+1),T.size i):
  ∃V:Fin (T.N+1)→Form k,(∀i:Fin (T.N+1),V i∈tranche k T i.val)∧(∃i,V i≠0) ∧
   ∀a (y:Form k),lineX (pin a)^T.M∣ ∑i:Fin (T.N+1),
    (xx 3+lineX (pin a)*y)^i.val*tube (pin a) (msg a) (V i):=by
 by_contra he
 have hk (v:Inputs k T) (_:v∈(⊤ : Submodule k (Inputs k T)))
   (hv:∀a,send (pin a) (msg a) T v=0):v∈(⊥ : Submodule k (Inputs k T)):=by
  refine(Submodule.mem_bot k).mpr ?_
  by_contra h₀
  apply he
  refine⟨fun i=>(v i).val,fun i=>(v i).property,?_,?_⟩
  · by_contra! h
    exact h₀ (funext fun i=>Subtype.ext (h i))
  intro a y
  have H:=congrFun (hv a) y
  rwa[send_val,Pi.zero_apply,project_zero] at H
 let:∀a:ι,Module k (Output (pin a) T.M):=
  fun a=>inferInstanceAs (Module k (Output (pin a) T.M))
 have H:=simultaneous (k:=k) (M:=Inputs k T) (V:=⊤) (W:=⊥) (I:=ι)
  (P:=fun a=>Output (pin a) T.M) (fun a=>send (pin a) (msg a) T) hk
 simp only[finrank_bot,Nat.add_zero,finrank_top,dimension] at H
 have ht:=H.trans (sum_le_sum (fun a _=>sent_bound (pin a) (msg a) T))
 rw[sum_const,card_univ,hn,smul_eq_mul] at ht
 exact surplus.not_ge ht
end Quota
end Aster71.Contact.Mix
end
end PartP16MixPick
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.quartic
theorem layer0:quartic.size 0=75578303545160∧quartic.bill 0=288774732:=by
 have ht (d:ℕ) (hd:d<35):good0 d:=by
  interval_cases d
  · exact portion_0_0
  · exact portion_0_1
  · exact portion_0_2
  · exact portion_0_3
  · exact portion_0_4
  · exact portion_0_5
  · exact portion_0_6
  · exact portion_0_7
  · exact portion_0_8
  · exact portion_0_9
  · exact portion_0_10
  · exact portion_0_11
  · exact portion_0_12
  · exact portion_0_13
  · exact portion_0_14
  · exact portion_0_15
  · exact nu5J
  · exact nu5K
  · exact nu5L
  · exact nu5M
  · exact nu5N
  · exact nu5O
  · exact nu5P
  · exact nu5Q
  · exact nu5R
  · exact nu5S
  · exact nu5T
  · exact nu5U
  · exact nu5V
  · exact nu5W
  · exact nu5X
  · exact nu5Y
  · exact nu5Z
  · exact nu50
  · exact nu51
 have hh:=tabulate quartic 0 a0 b0 ht
 rw[hh.1,hh.2]
 decide+kernel
end Aster71.Contact.Mix.Quota.quartic
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.quartic
theorem surplus:262144*(∑i∈range 2,quartic.bill i) < ∑i∈range 2,quartic.size i:=by
 simp only[sum_range_succ,sum_range_zero,layer0.1,layer0.2,layer1.1,layer1.2]
 decide
end Aster71.Contact.Mix.Quota.quartic
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16FourthRightSum
set_option linter.all false
set_option Elab.async false
section UnitFourthEquation
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Mix.Quota
theorem interpolate{ι:Type} [Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144):
  ∃F∈tranche k quartic 0, ∃G∈tranche k quartic 1,(F≠0∨G≠0) ∧
   ∀i,lineX (pin i)^173∣tube (pin i) (msg i) F+xx 3*tube (pin i) (msg i) G ∧
    lineX (pin i)^172∣tube (pin i) (msg i) G:=by
 obtain⟨V,hV,ne,h⟩:=Mix.Quota.interpolate (T:=quartic) pin msg hn quartic.surplus
 change Fin 2→Form k at V
 refine⟨V 0,hV 0,V 1,hV 1,?_,?_⟩
 · obtain⟨i,hi⟩:=ne
   change Fin 2 at i
   fin_cases i
   · exact Or.inl hi
   exact Or.inr hi
 intro i
 have hh (y:Form k):lineX (pin i)^173∣tube (pin i) (msg i) (V 0) +
   (xx 3+lineX (pin i)*y)*tube (pin i) (msg i) (V 1):=by
  have hu:=h i y
  change lineX (pin i)^173∣ ∑j:Fin 2,(xx 3+lineX (pin i)*y)^j.val*tube (pin i) (msg i) (V j) at hu
  simpa[Fin.sum_univ_two] using hu
 constructor
 · simpa only[mul_zero,add_zero] using hh 0
 have hx:=dvd_sub (hh 1) (hh 0)
 rw[mul_one,mul_zero,add_zero,add_sub_add_left_eq_sub,add_mul,add_sub_cancel_left] at hx
 rw[show 173=172+1 by decide,pow_succ'] at hx
 exact(mul_dvd_mul_iff_left (lineX_ne _)).mp hx
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable{P:Polynomial k}
def last(P:Polynomial k):=Polynomial.derivative (state P 3)
theorem higher(α:k)(P:Polynomial k):
  localX α^5∣4*defect (localX α) (Polynomial.C (P.eval α)) (state P)+localX α^4*last P:=by
 induction P using Polynomial.induction_on with
 | C x=>simp[last,defect,state]
 | add P Q hp hq=>
  convert dvd_add hp hq using 1
  simp only[last,Polynomial.eval_add,state_add,defect,map_add,Pi.add_apply]
  ring
 | monomial n x hp=>
  generalize he:Polynomial.C x*Polynomial.X^n=P at hp
  rw[pow_succ _ n,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X]
  have h:4*defect (localX α) (Polynomial.C (P.eval α*α)) (state (P*Polynomial.X)) +
    localX α^4*last (P*Polynomial.X)=Polynomial.C α *
    (4*defect (localX α) (Polynomial.C (P.eval α)) (state P)+localX α^4*last P) +
    localX α^5*last P:=by
   rw[last,last,state_mul]
   simp only[defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul,
    Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,state,
    Polynomial.derivative_ofNat]
   ring
  rw[h]
  exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)
variable[CharP k 2130706433]
theorem read_four(hp:P.eval α=β)
  (hF:lineX α^173∣tube α β F+xx 3*tube α β G)
  (hG:lineX α^172∣tube α β G):
  localX α^173∣24*eval (state P) F-last P*eval (state P) G:=by
 subst β
 obtain⟨y,h₁,h₂,h₃,h₄⟩:=
  (state_moves α P).output (six_unit (RingHom.id (Polynomial k)))
 have ht (U:Form k):eval y (tube α (P.eval α) U)=eval (state P) U:=by
  induction U using MvPolynomial.induction_on with
  | C p=>rw[tube_C,eval_C,eval_C]
  | add U V h k=>rw[map_add,map_add,map_add,h,k]
  | mul_X U i ih=>
   rw[map_mul,map_mul,map_mul,ih,tube_X,eval_X]
   congr 1
   fin_cases i<;>simp[lead,lineX,eval_C,eval_X,h₁,h₂,h₃,h₄]
 have h:=higher α P
 rw[defect,h₁,h₂,h₃,h₄,show localX α^5=localX α^4*localX α by ring] at h
 have he:localX α∣24*y 3+last P:=by
  apply(mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α≠0 from Polynomial.X_sub_C_ne_zero α))).mp
  convert h using 1
  ring
 have hy:=map_dvd (eval y) hF
 rw[map_pow,lineX,eval_C,map_add,map_mul,ht,ht,eval_X] at hy
 have hh:=mul_dvd_mul he (read_order (P:=P) rfl hG)
 rw[←pow_succ'] at hh
 convert dvd_sub (dvd_mul_of_dvd_right hy 24) hh using 1
 ring
theorem vanishing(ρ:K →+* k)(fam:Family)(fit:Fits fam 132145)
  (hF:altitude 132145 F<173*178295)
  (hG:altitude 132145 G<173*178295-132145)
  (h:∀i,lineX (grid ρ i)^173∣tube (grid ρ i) (word ρ fam i) F +
    xx 3*tube (grid ρ i) (word ρ fam i) G ∧
    lineX (grid ρ i)^172∣tube (grid ρ i) (word ρ fam i) G)
  {z:K}(hz:z∈fam.labels):
  let P:=(fam.g z).map ρ
  24*eval (state P) F=last P*eval (state P) G:=by
 intro P
 have hd:P.natDegree≤132145:=(Polynomial.natDegree_map_le ..).trans (fit z hz)
 have he:(last P).natDegree≤132145:=
  (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (state_deg hd 3))
 by_contra ht
 obtain⟨s,hs,hq⟩:=chosen ρ fam hz
 have hb:=roots_bound (J:=s) (μ:=fun _=>173) (grid_inj ρ) (sub_ne_zero.mpr ht)
  (fun i hi=>read_four (hq i hi) (h i).1 (h i).2)
 rw[sum_const,hs,smul_eq_mul] at hb
 have ha:=Polynomial.natDegree_sub_le (24*eval (state P) F) (last P*eval (state P) G)
 have h1:=Polynomial.natDegree_mul_le (p:=(24:Polynomial k)) (q:=eval (state P) F)
 have h2:=Polynomial.natDegree_mul_le (p:=last P) (q:=eval (state P) G)
 have h3:=read_degree hd F
 have h4:=read_degree hd G
 have h₀:(24:Polynomial k).natDegree=0:=by
  rw[←map_ofNat (Polynomial.C (R:=k)),Polynomial.natDegree_C]
 omega
structure Result(ρ:K →+* k) (fam:Family) (F G:Form k):Prop where
 live:F≠0∨G≠0
 left:F.totalDegree≤233∧Raw.index F≤103
 right:G.totalDegree≤232∧Raw.index G≤99
 fh:altitude 132145 F<173*178295
 gh:altitude 132145 G<173*178295-132145
 hits:∀z∈fam.labels,let P:=(fam.g z).map ρ
  24*eval (state P) F=last P*eval (state P) G
theorem exists_equation(ρ:K →+* k)(fam:Family)(fit:Fits fam 132145):
  ∃F G,Result ρ fam F G:=by
 obtain⟨F,hF,G,hG,ne,hit⟩:=interpolate (grid ρ) (word ρ fam) IRSProfile.card_index
 obtain⟨hf,ha⟩:=(physical_iff (by decide:0<quartic.ceiling 0)).mp (Mix.Quota.collect_physical (T:=quartic) (i:=0) (x:=F) hF)
 obtain⟨hg,hb⟩:=(physical_iff (by decide:0<quartic.ceiling 1)).mp (Mix.Quota.collect_physical (T:=quartic) (i:=1) (x:=G) hG)
 exact⟨F,G,ne,full_box.mp (box_mono le_rfl le_rfl (by decide:29≤103) hf),
  full_box.mp (box_mono le_rfl le_rfl (by decide:28≤99) hg),
  ha,hb,fun _ hz=>vanishing ρ fam fit ha hb hit hz⟩
end Aster71.Contact.JointSeed.Fourth
end
end UnitFourthEquation
end PartP16FourthRightSum
end
