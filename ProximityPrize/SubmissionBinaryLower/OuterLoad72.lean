import ProximityPrize.SubmissionBinaryLower.OuterForce72
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.Outer72
open Polynomial B6401ContactKerD B6402SeedCoordinates B6402MixedDegree
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
open B6401QuotInterp B6402QuotientSpace
structure Gate (f:P) (h:B) (H:ℕ):Prop where
 hn:h≠0
 ht:peak h H
 all:∀ y,h∣cf f 1 y
 top:h=1∨head f≠0
def atSeed (a:B) (z:K) := a.map (evalRingHom z)
structure Clear {I:Type*} (x:I→K) (f:P) (h:B) (z:K):Prop where
 hn:atSeed h z≠0
 degree:(atSeed h z).natDegree=h.natDegree
 lead:IsCoprime (atSeed h z) (atSeed (head f) z)
 grid:∀ i,IsCoprime (atSeed h z) (X-C (x i))
def atMessage (z:K) (p:A):P→+*A:=
 (evalRingHom p.derivative).comp ((mapRingHom (evalRingHom p)).comp
  (mapRingHom (mapRingHom (mapRingHom (evalRingHom z)))))
theorem atMessage_apply (z:K) (p:A) (g:P):atMessage z p g=evalContact (evalZContact g z) p:=rfl
theorem atMessage_const (z:K) (p:A) (a:B):atMessage z p (C (C a))=atSeed a z:=by
 simp[atMessage,atSeed]
def sourceMap (w W s q T:ℕ): (Slots w W s q T→ K)→ₗ[K]P where
 toFun:=source q T
 map_add':=source_add
 map_smul' b u:=by rw[source_smul,Algebra.smul_def];rfl
def filterMap (f:P) (n:ℕ):P→ₗ[K]P:=by
 classical
 exact if hf:Five f then remMap f hf n else 0
def checkMap (f:P) (h:B) (w W s q T H b M N J:ℕ):
 (Slots w W s q T→ K)→ₗ[K]Batch h s b M N H :=
 (batch h s b M N H).comp ((filterMap f (J-4)).comp (sourceMap w W s q T))
theorem at_message {f g:P} {h:B} {b n:ℕ} (z:K) (p:A)
 (dv:∀r y,h^(2*b)∣cf (reduce f n g) r y)
 (hl:IsCoprime (atSeed h z) (atSeed (head f) z)) (root:evalContact (evalZContact f z) p=0):
 atSeed h z^(2*b)∣evalContact (evalZContact g z) p:=by
 let l:=atMessage z p
 have e:l f=0:=root
 have d:C (C (h^(2*b)))∣reduce f n g:=by
  rw[C_dvd_iff_dvd_coeff];intro r;rw[C_dvd_iff_dvd_coeff];exact dv r
 obtain ⟨u,hu⟩:=reduce_dvd f g n
 have t:=congrArg l hu
 rw[map_add,map_mul,map_pow,map_mul,e,zero_mul] at t
 have du:=map_dvd l d
 rw[show l (C (C (h^(2*b))))=atSeed _ _ from atMessage_const ..,atSeed,Polynomial.map_pow] at du
 rw[show l (C (C (head f)))=atSeed _ _ from atMessage_const ..] at t
 apply (hl.pow (m:=2*b) (n:=n)).dvd_of_dvd_mul_left
 exact (dvd_add_right du).mp (t.symm ▸ dvd_zero _)

theorem zero_message {I:Type*} [Fintype I] (x:I↪K) (p:A) (n:I→ℕ)
  (root: ∀ i,(X-C (x i))^(n i)∣p) {f:P} {h:B} {z:K} {b:ℕ}
  (safe:Clear x f h z) (div:atSeed h z^(2*b)∣p)
  (load:p.natDegree<2*b*h.natDegree+∑ i,n i):p=0:=by
 obtain ⟨g,rfl⟩:=div
 by_cases e:g=0
 ·rw[e,mul_zero]
 rw[natDegree_mul (pow_ne_zero _ safe.hn) e,natDegree_pow,safe.degree] at load
 have hg:g=0:=B6407MixedRegular.zero_of_root_orders x _ n
  (fun i=>((safe.grid i).symm.pow).dvd_of_dvd_mul_left (root i)) (by omega)
 exact (e hg).elim
open B6407TotalDegree
structure Paid (f g:P) (h:B) (b:ℕ):Prop where
 lift:∀ z:K,IsCoprime (atSeed h z) (atSeed (head f) z)→∀ p:A, evalContact (evalZContact f z) p=0 →
   atSeed h z^(2*b) ∣ evalContact (evalZContact g z) p
theorem paid {f:P} {h:B} {w W s q T H b M N J D:ℕ}
 (hw:0<w) (hj:5≤J)
 (hs:f.natDegree=1) (hi:contactDeriv f=0) (cap:∀i,(f.coeff i).natDegree≤5)
 (hc:(f.coeff 1).natDegree=4) (ht:mixed q f≤H)
 (hwf:wdeg w f≤D+5*w) (gate:Gate f h H)
 (lm:W+(J-4)*D<2*M) (ln:T+(J-4)*H<N)
 (u:Slots w W s q T→K) (ut:totalDegree (source q T u)≤J)
 (eu:checkMap f h w W s q T H b M N J u=0):
 Paid f (source q T u) h b:=by
 constructor;intro z hl p hr
 rcases gate.top with e|e
 ·simp[e,atSeed]
 have hf:Five f:=⟨hi,hs.le,e,fun i j hj=>coeff_eq_zero_of_natDegree_lt ((cap i).trans_lt hj),hc.le⟩
 have hg:Cap (source q T u) (J-4+4):=by
  intro r y hy
  exact (totalDegree_le.mp ut) r y (by omega)
 have hit:batch h s b M N H (reduce f (J-4) (source q T u))=0:=by
  unfold checkMap filterMap at eu
  rw[dif_pos hf] at eu
  exact eu
 obtain ⟨inv,sl,fw,fm⟩:=source_bounds hw u
 exact at_message z p (force_all hf (fits_of hwf ht) (fits_of fw fm) gate.ht gate.all sl hg inv lm ln hit) hl hr
end
end ProximityPrize.SubmissionBinaryLower.Outer72
