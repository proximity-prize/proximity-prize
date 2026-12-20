import ProximityPrize.SubmissionLower.PanelCore85
import ProximityPrize.SubmissionLower.PanelPack85_306
import ProximityPrize.SubmissionLower.PanelPack85_329
import ProximityPrize.SubmissionLower.PanelPack85_339
import ProximityPrize.SubmissionLower.PanelPack85_344
import ProximityPrize.SubmissionLower.PanelPack85_348
import ProximityPrize.SubmissionLower.PanelPack85_351
import ProximityPrize.SubmissionLower.PanelPack85_353
import ProximityPrize.SubmissionLower.PanelPack85_355
import ProximityPrize.SubmissionLower.PanelPack85_358
import ProximityPrize.SubmissionLower.PanelPack85_362
import ProximityPrize.SubmissionLower.PanelPack85_366
import ProximityPrize.SubmissionLower.PanelPack85_373
import ProximityPrize.SubmissionLower.PanelPack85_379
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2b (GenJets)
open Koala6978.Jet4.Subcase2bCore
open Part41
open Part19 (Messages6979)
open scoped Classical BigOperators
local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {J:Columns} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}

open Solve12.Packs

def Fees85 (u:ℕ) (v:Shape):Prop:=
  u=306 ∧ v=vU306 ∨
  u=329 ∧ v=vU329 ∨
  u=339 ∧ v=vU339 ∨
  u=344 ∧ v=vU344 ∨
  u=348 ∧ v=vU348 ∨
  u=351 ∧ v=vU351 ∨
  u=353 ∧ v=vU353 ∨
  u=355 ∧ v=vU355 ∨
  u=358 ∧ v=vU358 ∨
  u=362 ∧ v=vU362 ∨
  u=366 ∧ v=vU366 ∨
  u=373 ∧ v=vU373 ∨
  u=379 ∧ v=vU379

theorem shares85 {u:ℕ} {v:Shape} (fees:Fees85 u v) :
    0 < u ∧ u * common85.b ≤ v.b ∧ u * common85.j ≤ v.j:=by
  rcases fees with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem available85 (src:D.Source85 J) (hn:W≠0) (hw:InBox (shape4 W) bank)
    (sp:Proof05.SplitAt 350 W H n a) :
    ∃ (u:ℕ) (v:Shape), Fees85 u v ∧
      1920*u*mass D.data D.T H ≤ dot v (ch (shape4 H)):=by
  have hh:H≠0:=left_ne_zero_of_mul (show H * (∏ i ∈ range n, a i) ≠ 0 from sp.eq ▸ hn)
  have e306:=first85 src hn hw sp
  rcases more85 src sp plan306 (by decide) with h306|e329
  · exact ⟨306,vU306,Or.inl ⟨rfl,rfl⟩,
      raw85 src hh e306 h306 (by decide) (by decide) packU306⟩
  rcases more85 src sp plan329 (by decide) with h329|e339
  · exact ⟨329,vU329,Or.inr (Or.inl ⟨rfl,rfl⟩),
      raw85 src hh e329 h329 (by decide) (by decide) packU329⟩
  rcases more85 src sp plan339 (by decide) with h339|e344
  · exact ⟨339,vU339,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),
      raw85 src hh e339 h339 (by decide) (by decide) packU339⟩
  rcases more85 src sp plan344 (by decide) with h344|e348
  · exact ⟨344,vU344,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))),
      raw85 src hh e344 h344 (by decide) (by decide) packU344⟩
  rcases more85 src sp plan348 (by decide) with h348|e351
  · exact ⟨348,vU348,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))),
      raw85 src hh e348 h348 (by decide) (by decide) packU348⟩
  rcases more85 src sp plan351 (by decide) with h351|e353
  · exact ⟨351,vU351,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))),
      raw85 src hh e351 h351 (by decide) (by decide) packU351⟩
  rcases more85 src sp plan353 (by decide) with h353|e355
  · exact ⟨353,vU353,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))),
      raw85 src hh e353 h353 (by decide) (by decide) packU353⟩
  rcases more85 src sp plan355 (by decide) with h355|e358
  · exact ⟨355,vU355,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))),
      raw85 src hh e355 h355 (by decide) (by decide) packU355⟩
  rcases more85 src sp plan358 (by decide) with h358|e362
  · exact ⟨358,vU358,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))),
      raw85 src hh e358 h358 (by decide) (by decide) packU358⟩
  rcases more85 src sp plan362 (by decide) with h362|e366
  · exact ⟨362,vU362,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))),
      raw85 src hh e362 h362 (by decide) (by decide) packU362⟩
  rcases more85 src sp plan366 (by decide) with h366|e373
  · exact ⟨366,vU366,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))))),
      raw85 src hh e366 h366 (by decide) (by decide) packU366⟩
  rcases more85 src sp plan373 (by decide) with h373|e379
  · exact ⟨373,vU373,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))))))),
      raw85 src hh e373 h373 (by decide) (by decide) packU373⟩
  have h379:=final85 src
  exact ⟨379,vU379,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl⟩)))))))))))),
      raw85 src hh e379 h379 (by decide) (by decide) packU379⟩
end Retained
end
end Koala6979.Proof07

