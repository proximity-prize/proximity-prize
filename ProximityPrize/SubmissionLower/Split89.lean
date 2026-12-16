import ProximityPrize.SubmissionLower.Range88
/-! Small independent proofs of the numerical leaves keep the memory use of
the kernel bounded. Adjacent boxes join by conjunction, and adjacent orders
join by composition. -/
set_option autoImplicit false
set_option Elab.async false
namespace Koala6979.Proof07.Retained
open Pass86 Solve12.Packs
variable {u v j b B t T p:ℕ} {l r:Tiles}

theorem splitB89
    (hl:coverCheck88 u v j b p t T l=true)
    (hr:coverCheck88 u v j (p+1) B t T r=true) :
    coverCheck88 u v j b B t T (.sb p l r)=true:=by
  rw [coverCheck88,hl,hr];rfl

theorem splitT89
    (hl:coverCheck88 u v j b B t p l=true)
    (hr:coverCheck88 u v j b B (p+1) T r=true) :
    coverCheck88 u v j b B t T (.st p l r)=true:=by
  rw [coverCheck88,hl,hr];rfl

theorem one89 (ok:u≤v ∧ v<398 ∧ norm89 u=norm89 v)
    (hl:coverCheck88 u v j (max ((j+2)/3) (norm89 u-5*j)) (32160/(430-v)) 0 (j/3) l=true) :
    Eligible88 j (v+1) → Eligible88 j u:=by
  apply range_ok88 [⟨v,l⟩]
  simp [checkedRange,hl,ok.1,ok.2.1,←ok.2.2]
end Koala6979.Proof07.Retained
