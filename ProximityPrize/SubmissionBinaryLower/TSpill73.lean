import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
lemma mG0{i r w g e q t m f c j b:ℤ}
  (h1:t=2*j+e)(h2:q=t+2*f)(h3:r=t+2*c)(h4:-i<=b)
  (h5:2*w-r<=max 0 (2*m-q)+2*i)
  (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2<=j+2*c)
  (n:0<=q)(h:0<=e)(a:e<=1):
  2*w<=r+2*i\/w+e<=r+g+i:=by
 by_cases d:2*w<=r+2*i
 ·exact Or.inl d
 right
 have k:1<=m:=by omega
 have l:(max 0 (q-(m+1)/2-b-i)+1)/2<=q/2:=by omega
 omega
private lemma mG1{b:oY}{n:TerminalPointNumbers}
  (p:aaH b n):
  let i:=b.qW
  let g:=n.secondNumerator
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=g-n.firstDirection
  2*w<=r+2*i\/w+n.finalSource<=r+g+i:=by
 intro i g r w
 have m:r=n.firstCoefficient+2*n.crossPolynomial:=by
  have h:=p.second_factor
  have z:=p.D_eq
  unfold r
  omega
 have f:2*n.shiftedRoot=r+n.wronskianOrder-2*w:=by
  have u:=p.w_eq
  have v:=p.amv
  have q:=p.wronskian
  unfold w g;omega
 have s:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
  have a:=p.polar_eq
  unfold w g;omega
 have k:0<=n.wronskianOrder:=by
  have u:=p.effective_pole_nonneg
  have v:=p.effective_pole_cap
  omega
 have d:2*w-r<=max 0 (2*n.effectivePole-n.wronskianOrder)+2*b.qW:=by
  have h:=p.aJQ
  have l:=p.Di
  have v:=p.amv
  unfold w g
  omega
 have c:=p.middle_plane
 unfold TerminalPointNumbers.HG TerminalPointNumbers.GP at c
 rw[p.umD] at c
 have e:n.firstNumerator-b.qW-(n.secondNumerator-w)-
   (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-b.qW)+1)/2<=n.secondCoefficient+2*n.crossPolynomial:=by
  have j:n.secondNumerator-w=n.firstDirection:=by unfold w g;omega
  rwa [j]
 have o:=p.second_source_simple
 exact mG0 p.second_factor p.wronskian m p.middle_lower d e k (by omega) (by omega)
lemma awP(data:A.OR B r)(a:aeF A r)(x:L):
  let i:=Fb D x
  let e:=ord x (ext (A.Rq B))
  let g:=ord x (ext (ji (A.tA B)))
  let r:=2*ord x (ext (A.aeo B))+e
  let w:=g-ord x (ext R)
  2*w<=r+2*i\/w+e<=r+g+i:=by
 obtain⟨kind,h⟩:=ujT D a.cap x
 obtain⟨m,p⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x h
 obtain⟨_,ai,av⟩:=h.aiF
 rw[ai]
 have b:=mG1 p
 exact b
