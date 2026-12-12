import ProximityPrize.SubmissionLower.Jet4_Low77Flags
import ProximityPrize.SubmissionLower.Jet4_Low77Nodes
import ProximityPrize.SubmissionLower.Jet4_Low77Power
import ProximityPrize.SubmissionLower.Jet4_Low77ProjectCatalog

set_option Elab.async false

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
noncomputable section
namespace Koala6977.Low.Primary
open Finset MvPolynomial Koala6977.Low.Cover
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k
open Koala6978.Jet4.Subcase2bSound24k_V2 Koala6978.Jet4.Subcase2bSound24k_V4
open Koala6978.Jet4.Subcase2bTables24k

deriving instance DecidableEq for Koala6977.Low.Mark.Params
deriving instance DecidableEq for Koala6977.Low.Cover.Bounds

structure Ticket where
  box : Bounds
  minW : Nat
  mass : Nat
  order : Nat
  fee : Nat
deriving Inhabited, DecidableEq

def universal : Bounds := ⟨0,0,0,534,534,534⟩

def Sem (x : Ticket) : Prop :=
  ∀ {k ι : Type} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι), Bent ctx → capW8000 ctx.CW*CAP_UNIT<ctx.M → Projected ctx →
    FitsG ctx x.box → x.minW≤ctx.CW → x.mass*CAP_UNIT<ctx.M → rank ctx x.order≤x.fee

def audited {α : Type} {p : α → Prop} (s : Store α p) (i : Nat) : Option {v : α // p v} :=
  match h : s.get i with
  | none => none
  | some v => some ⟨v,s.sound _ _ h⟩

structure Inputs where
  roots : RootStore
  nodes : Store TileNode (fun n => n.ok roots=true)
  flags : Store FlagReceipt.Entry (fun v=>FlagReceipt.entryOK v=true)
  slopes : Store Alpha.Entry (fun v=>Alpha.entryOK v=true)
  powers : Store Fixed.Entry (fun v=>Fixed.entryOK v=true)
  cuts : Store Atom.Cut (fun c=>Atom.check c=true)
  points : Store Bank.Point (fun p=>p.ok=true)
  tails : Nat → Nat
  tailValid : ∀ r, r≤4321 → (∑ t ∈ Ico r 4321,Bank.fullSlice t)≤tails r
  projs : Store ProjPrice (fun e=>e.ok cuts points tails=true)

inductive Ref where
  | flag | alpha | power | oldBp | freshBp | weight | projected
deriving Inhabited, DecidableEq

structure Code where
  kind : Ref
  i : Nat
  j : Nat
  r : Nat
  fee : Nat
deriving Inhabited

def TileNode.tile (n : TileNode) : TileCert :=
  let p := n.p
  ⟨p.bl,p.bh,p.jl,p.jh,p.tl,p.th,n.ex,mkBAGram (Mark.markBox p),n.a,false,#[]⟩

def decode (s : Inputs) (z : Code) : Option {x : Ticket // Sem x} := do
  match z.kind with
  | .flag =>
    let ⟨n,hn⟩ ← audited s.nodes z.i
    let ⟨e,he⟩ ← audited s.flags z.j
    if h : n.p=e.p then
      return ⟨⟨paramsBox n.p,0,0,e.r,e.fee⟩,by
        intro k ι _ _ _ ctx bent mass geo fit hw hm
        have f := (node_sound ctx bent mass.le hn fit).1.use
        exact FlagReceipt.receipt_sound ctx e.p (h ▸ f) he⟩
    else none
  | .alpha =>
    let ⟨n,hn⟩ ← audited s.nodes z.i
    let ⟨e,he⟩ ← audited s.slopes z.j
    if h : n.p=e.node.p ∧ n.ex=e.node.ex ∧ n.a=e.node.a then
      return ⟨⟨paramsBox n.p,0,0,e.r,e.fee⟩,by
        intro k ι _ _ _ ctx bent mass geo fit hw hm
        obtain ⟨f,rates⟩ := node_sound ctx bent mass.le hn fit
        have h0 := Alpha.cap_sound ctx n.p f.use f.weights f.count f.posB f.posJ f.posT f.posW n.ex n.a rates e.r
        rw [h.1,h.2.1,h.2.2] at h0
        exact h0.trans (of_decide_eq_true he)⟩
    else none
  | .power =>
    let ⟨n,hn⟩ ← audited s.nodes z.i
    let ⟨e,he⟩ ← audited s.powers z.j
    if h : n.p=e.p ∧ n.ex=e.ex then
      return ⟨⟨paramsBox n.p,0,0,e.r,e.fee⟩,by
        intro k ι _ _ _ ctx bent mass geo fit hw hm
        obtain ⟨f,rates⟩ := node_sound ctx bent mass.le hn fit
        exact Fixed.check_sound ctx e.p (h.1 ▸ f.use) ((Nat.zero_le _).trans_lt mass) (h.2 ▸ rates.excess) he⟩
    else none
  | .oldBp =>
    let ⟨t,ht⟩ ← audited s.roots z.i
    match h : t.bps[z.j]? with
    | none => none
    | some bp =>
      if hB : t.isTypeA=false then
        return ⟨⟨tileBox t,0,0,bp.1,bp.2.1⟩,by
          intro k ι _ _ _ ctx bent mass geo fit hw hm
          have mem : bp ∈ t.bps := Array.mem_of_getElem? h
          exact (root_sound ctx bent mass.le t ht fit).2 hB bp (by simpa using mem)⟩
      else none
  | .freshBp =>
    let ⟨n,hn⟩ ← audited s.nodes z.i
    let ⟨t,_⟩ ← audited s.roots n.root
    let old ← t.bps[z.j]?
    let bp := (z.r,z.fee,old.2.2)
    if h : checkBp24k n.tile bp=true ∧ n.a.size=14 ∧ (List.range 14).all (fun i => 0<n.a[i]!)=true then
      return ⟨⟨paramsBox n.p,0,0,z.r,z.fee⟩,by
        intro k ι _ _ _ ctx bent mass geo fit hw hm
        obtain ⟨f,rates⟩ := node_sound ctx bent mass.le hn fit
        have hM := (Nat.mul_le_mul_right CAP_UNIT (min_le_left (capW8000 ctx.CW) CAP_W24K_MAX)).trans mass.le
        exact single_bound_77 ctx n.tile bp f.use.lowerB f.use.upperB f.use.lowerJ f.use.upperJ f.use.lowerT
          f.use.upperT f.posB f.posJ f.posT hM rates h.2.1 (fun i hi => of_decide_eq_true
            (List.all_eq_true.mp h.2.2 _ (List.mem_range.mpr hi))) rfl h.1⟩
    else none
  | .weight =>
    if hr : 0<z.r then
      return ⟨⟨universal,z.i,0,z.r,wCapCountN24kF wSubTree24k z.r z.i⟩,by
        intro k ι _ _ _ ctx bent mass geo fit hw hm
        change rank ctx z.r ≤ wCapCountN24kF wSubTree24k z.r z.i
        rw [wCapCountN24kF_eq]
        exact wCapCountN24k_sound ctx (wSub := mkWSubTable wSubTree24k) (mkWSubTable_valid (wSubF := wSubTree24k) wSubTree24k_valid) (r := z.r) (W_lo := z.i) hr hw⟩
    else none
  | .projected =>
    let ⟨p,hp⟩ ← audited s.projs z.i
    return ⟨⟨universal,0,p.mass,p.order,p.fee⟩,by
      intro k ι _ _ _ ctx bent mass geo fit hw hm
      exact projection_price ctx geo s.cuts s.points s.tails s.tailValid hp hm⟩

end Koala6977.Low.Primary

namespace Koala6977.Low.Primary
def readTicket (s : Inputs) (c : Code) := (decode s c).map Subtype.val

theorem meta_sound {s : Inputs} {c : Code} {x : Ticket} (h : readTicket s c = some x) : Sem x := by
  unfold readTicket at h
  cases h0 : decode s c with
  | none => simp [h0] at h
  | some y =>
    have hy : y.val=x := by simpa [h0] using h
    subst x
    intro k ι _ _ _ ctx
    exact y.property ctx

structure Indexed where
  code : Code
  ticket : Ticket

def Indexed.ok (s : Inputs) (v : Indexed) := decide (readTicket s v.code = some v.ticket)

def ticketStore (s : Inputs) (v : Store Indexed (fun a=>a.ok s=true)) : Store Ticket Sem where
  get i := (v.get i).map Indexed.ticket
  sound i t h := by
    cases he : v.get i with
    | none => simp [he] at h
    | some a =>
      have ha : a.ticket=t := by simpa [he] using h
      subst t
      intro k ι _ _ _ ctx
      exact meta_sound (s:=s) (c:=a.code) (x:=a.ticket) (of_decide_eq_true (v.sound _ _ he)) ctx

end Koala6977.Low.Primary
