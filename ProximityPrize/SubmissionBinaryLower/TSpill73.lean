import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
theorem SyH {i r w g e q t m f c j b:ℤ}
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i<=b)
    (h5:2*w-r<=max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2<=j+2*c)
    (hq:0<=q) (he:0<=e) (he1:e<=1):
    2*w<=r+2*i \/w+e<=r+g+i:=by
  by_cases hs:2*w<=r+2*i
  .exact Or.inl hs
  right
  have hm:1<=m:=by omega
  have hp:(max 0 (q-(m+1)/2-b-i)+1)/2<=q/2:=by omega
  omega
private theorem K2 {kind:ZR} {n:lI}
    (p:AIk kind n):
    let i:=kind.lowAllowance
    let g:=n.Np
    let r:=2*n.Xq+n.RE
    let w:=g-n.W4
    2*w<=r+2*i \/w+n.RE<=r+g+i:=by
  intro i g r w
  have sr:r=n.AVK+2*n.ABa:=by
    have h:=p.Zd
    have z:=p.AmH
    unfold r
    omega
  have pair:2*n.BQf=r+n.AI5-2*w:=by
    have u:=p.Cfw
    have v:=p.BJv
    have q:=p.tX
    unfold w g;omega
  have pm:n.BMB=n.leading+2*n.Np-2*w:=by
    have a:=p.CCq
    unfold w g;omega
  have nq:0<=n.AI5:=by
    have u:=p.Bxn
    have v:=p.CQ7
    omega
  have shift:2*w-r<=max 0 (2*n.AGU-n.AI5)+2*kind.lowAllowance:=by
    have h:=p.CLx
    have l:=p.XC
    have v:=p.BJv
    unfold w g
    omega
  have cost:=p.B84
  unfold lI.AXk lI.ATJ at cost
  rw [p.umD] at cost
  have MO:n.Ajb-kind.lowAllowance-(n.Np-w)-
      (max 0 (n.AI5-(n.AGU+1)/2-n.middle-kind.lowAllowance)+1)/2<=n.Aiw+2*n.ABa:=by
    have eq:n.Np-w=n.W4:=by unfold w g;omega
    rwa [eq]
  have src:=p.A7M
  exact SyH p.Zd p.tX sr p.Avg shift MO nq (by omega) (by omega)
theorem BS3 (data:A.AFC B r) (input:AaX A r) (x:L):
    let i:=oM D x
    let e:=ord x (ext (A.AHp B))
    let g:=ord x (ext (KT (A.WT B)))
    let r:=2*ord x (ext (A.AZE B))+e
    let w:=g-ord x (ext R)
    2*w<=r+2*i \/w+e<=r+g+i:=by
  obtain ⟨kind,h⟩:=ujT D input.Kw x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.Kw input.ADn x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai]
  have Bv9:=K2 p
  exact Bv9
end
end ProximityPrize.SubmissionBinaryLower.T60
