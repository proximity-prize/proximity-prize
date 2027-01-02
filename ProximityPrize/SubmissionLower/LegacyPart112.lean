-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart005
import ProximityPrize.Benchmark.TargetLower
import ArkLib.Data.CodingTheory.ListDecodability.AgreementRadius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_Fast014
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
section
namespace ieG.Principal
noncomputable section
open Polynomial Finset CoreDefinitions Code LinearCode
open scoped BigOperators
local instance lEo (P:Prop):Decidable P:=Classical.propDecidable P
variable{F ι:Type} [Field F][Fintype ι][DecidableEq ι]
def lEm(x:ι→F)(u v:ι→F)(k A:ℕ)(γ:F):Prop:=
 ∃S:Finset ι,A≤S.card ∧
  kW0 x (fun i=>u i+γ*v i) k S ∧
  ¬ (kW0 x u k S∧kW0 x v k S)
end
end ieG.Principal
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace ieG.lEn
noncomputable section
open Polynomial Finset
open scoped BigOperators
variable{F ι:Type} [Field F][Fintype ι][DecidableEq ι]
theorem lEq(σ:F →+* F)(P:(Polynomial F))(a:F)
  (ha:σ a=a):(P.map σ).eval a=σ (P.eval a):=by
 simpa only[ha] using (Polynomial.eval_map_apply σ a (p:=P))
end
end ieG.lEn
end
section
set_option maxHeartbeats 1000000
namespace ieG.lEn
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable{F ι:Type} [Field F][DecidableEq F][Fintype ι][DecidableEq ι]
theorem lEw(x:ι→F)(hx:Function.Injective x)(P:(Polynomial F))(hP:P≠0)
  (S:Finset ι)(hS:∀i∈S,P.eval (x i)=0):S.card≤P.natDegree:=by
 have h:(S.image x).card≤P.natDegree:=Polynomial.card_le_degree_of_subset_roots
  (fun a ha=>(Polynomial.mem_roots hP).mpr (by
   obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
   exact hS i hi))
 simpa only[Finset.card_image_of_injective S hx] using h
end
end ieG.lEn
end
section
namespace ieG.Principal
noncomputable section
open Polynomial Finset CoreDefinitions Code LinearCode
open scoped BigOperators
variable{F ι:Type} [Field F][Fintype F][Fintype ι][DecidableEq ι]
theorem lEv(x:ι ↪ F)(w:ι→F)
  (k:ℕ)[NeZero k](T:Finset ι):
  projectedWord w T∈projectedCodeSubmod (ReedSolomon.code x k) T↔
   kW0 x w k T:=by
 classical
 rw[LinearCode.mem_projectedCodeSubmod_iff]
 constructor
 · rintro ⟨c,hc,hproj⟩
   obtain⟨P,hP,heval⟩:=ReedSolomon.mem_code_iff_eval_of_ne_zero.mp hc
   refine⟨P,Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hP),?_⟩
   intro i hi
   have h:=congrFun hproj ⟨i,hi⟩
   change w i=c i at h
   exact(heval i).trans h.symm
 · rintro ⟨P,hP,hPv⟩
   have hPn:P.natDegree<k:=by
    by_cases h0:P=0
    · simpa[h0] using NeZero.pos k
    · exact(Polynomial.natDegree_lt_iff_degree_lt h0).mpr hP
   refine⟨fun i=>P.eval (x i), ?_, ?_⟩
   · exact ReedSolomon.mem_code_iff_eval_of_ne_zero.mpr ⟨P,hPn,fun _=>rfl⟩
   · funext i
     exact(hPv i.val i.property).symm
theorem ieT(x:ι ↪ F)(U:Fin 2→ι→F)
  (k A:ℕ)[NeZero k](δ:ℝ)
  (hthreshold:∀T:Finset ι,
   (Fintype.card ι:ℝ)*(1-δ)≤T.card→ A≤T.card)
  (γ:F)(hmca:IsMCA (AffineLineGenerator F) (ReedSolomon.code x k) γ U δ):
  lEm x (U 0) (U 1) k A γ:=by
 classical
 obtain⟨T,hT,hcomb,j,hj⟩:=hmca
 refine⟨T,hthreshold T hT,?_,?_⟩
 · apply(lEv x _ k T).mp
   simpa[AffineLineGenerator,Fin.sum_univ_two,smul_eq_mul,mul_comm] using hcomb
 · intro h
   fin_cases j
   · exact hj ((lEv x _ k T).mpr h.1)
   · exact hj ((lEv x _ k T).mpr h.2)
end
end ieG.Principal
end
end
section
namespace ieN.C64
open Polynomial Code LinearCode CoreDefinitions
open ProximityPrize.Benchmark
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
abbrev K:=IRSProfile.Field
abbrev I:=IRSProfile.Index
abbrev ieK:=Fin 2→I→Fin IRSProfile.interleaving→K
local instance:DecidableEq K:=Classical.decEq K
theorem ieY:Fintype.card K=(2130706433:ℕ)^6:=by
 rw[KoalaBear.card_ext6]
 rfl
theorem ieX:IRSProfile.code =
  ((ReedSolomon.code IRSProfile.domain 131072)^⋈(Fin IRSProfile.interleaving)):=by
 unfold IRSProfile.code ReedSolomon.Interleaved.irsCode
 rfl
end
end ieN.C64
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false
namespace ieG.Native
noncomputable section
open Polynomial Finset Matrix CoreDefinitions Code
open ProximityPrize.Benchmark
open scoped BigOperators
abbrev K:=IRSProfile.Field
abbrev I:=IRSProfile.Index
abbrev p:ℕ:=2130706433
local instance lEp (P:Prop):Decidable P:=Classical.propDecidable P
instance lEt:CharP K p:=
 charP_of_injective_algebraMap
  (R:=KoalaBear.Field) (A:=K) (algebraMap KoalaBear.Field K).injective p
theorem lEu(i:I):IRSProfile.domain i^p=IRSProfile.domain i:=by
 change (CompPoly.Extension.Ext.ofBaseRingHom KoalaBear.ext6Params
  (IRSProfile.baseNttDomain.node i))^p =
  CompPoly.Extension.Ext.ofBaseRingHom KoalaBear.ext6Params (IRSProfile.baseNttDomain.node i)
 rw[←map_pow]
 exact congrArg (CompPoly.Extension.Ext.ofBaseRingHom KoalaBear.ext6Params)
  (ZMod.pow_card (IRSProfile.baseNttDomain.node i))
end
end ieG.Native
end
end Merged_Fast014
section Merged_Fast015
set_option autoImplicit true
namespace ieN.ieL
noncomputable section
open Polynomial Code LinearCode CoreDefinitions
open ProximityPrize.Benchmark
open ieN.ieF
section
abbrev K:=IRSProfile.Field
abbrev I:=IRSProfile.Index
abbrev lEx:ModuleCode I K K:=ReedSolomon.code IRSProfile.domain 131072
local instance:DecidableEq K:=Classical.decEq K
end
section
abbrev A16:=Fin 2→Fin IRSProfile.interleaving→K
abbrev R16:=Fin 2×Fin 8
def ie2:ModuleCode I K A16:=IRSProfile.code ^⋈ (Fin 2)
local instance:DecidableEq K:=Classical.decEq K
local instance:DecidableEq A16:=Classical.decEq A16
def flatten(f:I→ A16):I→R16→K:=fun i r↦f i r.1 r.2
theorem flatten_injective:Function.Injective flatten:=by
 intro f g h
 funext i j r
 exact congrFun (congrFun h i) (j,r)
theorem lEr(f w:I→ A16):
  ieO f w≤ ieO (flatten f) (flatten w):=by
 apply kXf f w (flatten f) (flatten w)
 intro i he
 funext r
 exact congrFun (congrFun he r.1) r.2
theorem lEs(f:I→ A16)(hf:f∈ie2):
  ∀r:R16,(fun i↦flatten f i r)∈lEx:=by
 change ∀j:Fin 2, ∀r:Fin 8,(fun i↦f i j r)∈lEx at hf
 intro r
 exact hf r.1 r.2
end
end
end ieN.ieL
end Merged_Fast015
end
