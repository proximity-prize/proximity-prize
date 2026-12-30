import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.FQ
inductive E where
  | v:Nat ->E
  | k:Int ->E
  | add:E ->E ->E
  | sub:E ->E ->E
  | mul:Int ->E ->E
  | mulr:E ->Int ->E
  | neg:E ->E
inductive R where
  | le:E ->E ->R
  | lt:E ->E ->R
  | ge:E ->E ->R
  | gt:E ->E ->R
  | eq:E ->E ->R
noncomputable def get (l:List Int):Nat ->Int:=
  @List.rec Int (fun _=>Nat ->Int) (fun _=>0)
    (fun x _ ih i=>@Nat.casesOn (fun _=>Int) i x (fun j=>ih j)) l
noncomputable def den (env:List Int) (e:E):Int:=
  @E.rec (fun _=>Int) (fun i=>get env i) (fun c=>c) (fun _ _ x y=>x+y)
    (fun _ _ x y=>x -y) (fun c _ x=>c*x) (fun _ c x=>x*c) (fun _ x=> -x) e
noncomputable def EOV (env:List Int) (r:R):Prop:=
  @R.casesOn (fun _=>Prop) r (fun a b=>den env a<=den env b) (fun a b=>den env a<den env b)
    (fun a b=>den env a>=den env b) (fun a b=>den env a>den env b)
    (fun a b=>den env a=den env b)
@[reducible] noncomputable def All (env:List Int) (rs:List R):Prop:=
  @List.rec R (fun _=>Prop) True (fun r _ ih=>EOV env r/\ ih) rs
noncomputable def nrm (e:E):Nat:=
  @E.rec (fun _=>Nat) (fun _=>1) (fun c=>c.natAbs) (fun _ _ x y=>Nat.add x y)
    (fun _ _ x y=>Nat.add x y) (fun c _ x=>Nat.mul c.natAbs x) (fun _ c x=>Nat.mul c.natAbs x)
    (fun _ x=>x) e
noncomputable def ev (env:List Int) (e:E):Int:=
  @E.rec (fun _=>Int) (fun i=>get env i) (fun c=>c) (fun _ _ x y=>Int.add x y)
    (fun _ _ x y=>Int.sub x y) (fun c _ x=>Int.mul c x) (fun _ c x=>Int.mul x c)
    (fun _ x=>Int.neg x) e
noncomputable def val (env:List Int) (r:R):Int:=
  @R.casesOn (fun _=>Int) r (fun a b=>Int.sub (ev env b) (ev env a))
    (fun a b=>Int.sub (Int.sub (ev env b) (ev env a)) 1)
    (fun a b=>Int.sub (ev env a) (ev env b))
    (fun a b=>Int.sub (Int.sub (ev env a) (ev env b)) 1)
    (fun a b=>Int.sub (ev env b) (ev env a))
noncomputable def rn (r:R):Nat:=
  @R.casesOn (fun _=>Nat) r (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1)
    (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1) (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1)
    (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1) (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1)
noncomputable def isEq (r:R):Bool:=
  @R.casesOn (fun _=>Bool) r (fun _ _=>false) (fun _ _=>false) (fun _ _=>false)
    (fun _ _=>false) (fun _ _=>true)
noncomputable def run (env:List Int) (rs:List R):List Int ->Int × Nat × Bool:=
  @List.rec R (fun _=>List Int ->Int × Nat × Bool) (fun _=>(0,0,true))
    (fun r _ ih ws=>@List.casesOn Int (fun _=>Int × Nat × Bool) ws (0,0,true)
      (fun w ws'=>@Prod.casesOn Int (Nat × Bool) (fun _=>Int × Nat × Bool) (ih ws')
        (fun v mo=>@Prod.casesOn Nat Bool (fun _=>Int × Nat × Bool) mo
          (fun m ok=>(Int.add v (Int.mul w (val env r)),Nat.add m (Nat.mul w.natAbs (rn r)),
            (isEq r || decide (0<=w)) && ok))))) rs
noncomputable def FKa (B:Int):Int ->List Int ->Bool:=
  fun p l=>@List.rec Int (fun _=>Int ->Bool) (fun _=>true)
    (fun x _ ih p=>decide (x=p) && ih (Int.mul p B)) l p
noncomputable def fin (B:Int) (t:Int × Nat × Bool):Bool:=
  @Prod.casesOn Int (Nat × Bool) (fun _=>Bool) t (fun v mo=>
    @Prod.casesOn Nat Bool (fun _=>Bool) mo (fun m ok=>
      ok && decide (v<0) && decide (Int.neg v<=(m:Int)) && decide (2*(m:Int)<B)))
noncomputable def GXz (K3:List Int) (B:Int) (rs:List R) (ws:List Int):Bool:=
  FKa B B K3 && fin B (run K3 rs ws)
section Sound
theorem get_nil (i:Nat):get [] i=0:=rfl
theorem SHV (x:Int) (l:List Int):get (x::l) 0=x:=rfl
theorem SHU (x:Int) (l:List Int) (i:Nat):get (x::l) (i+1)=get l i:=rfl
variable (env:List Int)
theorem O8n (i:Nat):den env (.v i)=get env i:=rfl
theorem O8m (c:Int):den env (.k c)=c:=rfl
theorem den_add (a b:E):den env (.add a b)=den env a+den env b:=rfl
theorem OsE (a b:E):den env (.sub a b)=den env a -den env b:=rfl
theorem den_mul (c:Int) (a:E):den env (.mul c a)=c*den env a:=rfl
theorem Om3 (a:E) (c:Int):den env (.mulr a c)=den env a*c:=rfl
theorem OsD (a:E):den env (.neg a)= -den env a:=rfl
theorem DS2 (a b:Int):Int.sub a b=a -b:=rfl
theorem B4s:∀ e:E,ev env e=den env e
  | .v i=>rfl
  | .k c=>rfl
  | .add a b=>by
    show Int.add (ev env a) (ev env b)=den env a+den env b
    rw [B4s a,B4s b];rfl
  | .sub a b=>by
    show Int.sub (ev env a) (ev env b)=den env a -den env b
    rw [B4s a,B4s b];rfl
  | .mul c a=>by
    show Int.mul c (ev env a)=c*den env a
    rw [B4s a];rfl
  | .mulr a c=>by
    show Int.mul (ev env a) c=den env a*c
    rw [B4s a];rfl
  | .neg a=>by
    show Int.neg (ev env a)= -den env a
    rw [B4s a];rfl
theorem Pc7 (i:Nat):nrm (.v i)=1:=rfl
theorem Pc6 (c:Int):nrm (.k c)=c.natAbs:=rfl
theorem OtN (a b:E):nrm (.add a b)=nrm a+nrm b:=rfl
theorem OtQ (a b:E):nrm (.sub a b)=nrm a+nrm b:=rfl
theorem OtO (c:Int) (a:E):nrm (.mul c a)=c.natAbs*nrm a:=rfl
theorem OoA (a:E) (c:Int):nrm (.mulr a c)=c.natAbs*nrm a:=rfl
theorem OtP (a:E):nrm (.neg a)=nrm a:=rfl
def dot:List Int ->List Int ->Int
  | x::xs,e::es=>x*e+dot xs es
  | _,_=>0
def BC0:List Int ->List Int ->List Int
  | [],ys=>ys
  | x::xs,[]=>x::xs
  | x::xs,y::ys=>(x+y)::BC0 xs ys
def BBt (c:Int):List Int ->List Int
  | []=>[]
  | x::xs=>c*x::BBt c xs
def BbI:Nat ->List Int
  | 0=>[1]
  | n+1=>0::BbI n
theorem Dmv:∀ (xs ys env:List Int),dot (BC0 xs ys) env=dot xs env+dot ys env
  | [],ys,env=>by simp [BC0,dot]
  | x::xs,[],env=>by cases env<;>simp [BC0,dot]
  | x::xs,y::ys,[]=>by simp [BC0,dot]
  | x::xs,y::ys,e::es=>by
    simp only [BC0,dot,Dmv xs ys es];ring
theorem Dma (c:Int):∀ (xs env:List Int),dot (BBt c xs) env=c*dot xs env
  | [],env=>by simp [BBt,dot]
  | x::xs,[]=>by simp [BBt,dot]
  | x::xs,e::es=>by simp only [BBt,dot,Dma c xs es];ring
theorem My7:∀ (i:Nat) (env:List Int),dot (BbI i) env=get env i
  | 0,[]=>rfl
  | 0,e::es=>by simp [BbI,dot,SHV]
  | n+1,[]=>by simp [BbI,dot,get_nil]
  | n+1,e::es=>by simp [BbI,dot,SHU,My7 n es]
def lin:E ->List Int
  | .v i=>BbI (i+1)
  | .k c=>[c]
  | .add a b=>BC0 (lin a) (lin b)
  | .sub a b=>BC0 (lin a) (BBt (-1) (lin b))
  | .mul c a=>BBt c (lin a)
  | .mulr a c=>BBt c (lin a)
  | .neg a=>BBt (-1) (lin a)
theorem Cwv:∀ a:E,den env a=dot (lin a) (1::env)
  | .v i=>by
    rw [O8n,lin,My7];rfl
  | .k c=>by simp [O8m,lin,dot]
  | .add a b=>by rw [den_add,lin,Dmv,Cwv a,Cwv b]
  | .sub a b=>by
    rw [OsE,lin,Dmv,Dma,Cwv a,Cwv b];ring
  | .mul c a=>by rw [den_mul,lin,Dma,Cwv a]
  | .mulr a c=>by rw [Om3,lin,Dma,Cwv a];ring
  | .neg a=>by rw [OsD,lin,Dma,Cwv a];ring
def bnd (M:Nat) (xs:List Int):Prop:=∀ x∈xs,x.natAbs<=M
theorem LPw (M:Nat):bnd M []:=by simp [bnd]
theorem EqI {M:Nat} {x:Int} {xs:List Int}:bnd M (x::xs)↔x.natAbs<=M/\ bnd M xs:=by
  simp [bnd]
theorem FE9 {M N:Nat} {xs:List Int} (h:M<=N) (hx:bnd M xs):bnd N xs:=
  fun x hx'=>le_trans (hx x hx') h
theorem Dz1 {M N:Nat}:∀ {xs ys:List Int},bnd M xs ->bnd N ys ->bnd (M+N) (BC0 xs ys)
  | [],ys,_,hy=>FE9 (by omega) hy
  | x::xs,[],hx,_=>FE9 (by omega) hx
  | x::xs,y::ys,hx,hy=>by
    rw [EqI] at hx hy
    rw [BC0,EqI]
    exact ⟨le_trans (Int.natAbs_add_le x y) (Nat.add_le_add hx.1 hy.1),Dz1 hx.2 hy.2⟩
theorem DzV {M:Nat} (c:Int):∀ {xs:List Int},bnd M xs ->bnd (c.natAbs*M) (BBt c xs)
  | [],_=>LPw _
  | x::xs,hx=>by
    rw [EqI] at hx
    rw [BBt,EqI,Int.natAbs_mul]
    exact ⟨Nat.mul_le_mul_left _ hx.1,DzV c hx.2⟩
theorem LIE:∀ i:Nat,bnd 1 (BbI i)
  | 0=>by simp [bnd,BbI]
  | n+1=>by rw [BbI,EqI];exact ⟨by simp,LIE n⟩
theorem CxM:∀ a:E,bnd (nrm a) (lin a)
  | .v i=>by rw [Pc7,lin];exact LIE _
  | .k c=>by rw [Pc6,lin,EqI];exact ⟨le_refl _,LPw _⟩
  | .add a b=>by rw [OtN,lin];exact Dz1 (CxM a) (CxM b)
  | .sub a b=>by
    rw [OtQ,lin]
    have:=Dz1 (CxM a) (DzV (-1) (CxM b))
    simpa using this
  | .mul c a=>by rw [OtO,lin];exact DzV c (CxM a)
  | .mulr a c=>by rw [OoA,lin];exact DzV c (CxM a)
  | .neg a=>by
    rw [OtP,lin]
    have:=DzV (-1) (CxM a)
    simpa using this
def nfL:R ->List Int
  | .le a b=>BC0 (lin b) (BBt (-1) (lin a))
  | .lt a b=>BC0 (BC0 (lin b) (BBt (-1) (lin a))) [-1]
  | .ge a b=>BC0 (lin a) (BBt (-1) (lin b))
  | .gt a b=>BC0 (BC0 (lin a) (BBt (-1) (lin b))) [-1]
  | .eq a b=>BC0 (lin b) (BBt (-1) (lin a))
theorem LWf:dot [-1] (1::env)= -1:=by simp [dot]
theorem val_eq (r:R):val env r=dot (nfL r) (1::env):=by
  cases r with
  | le a b=>
    show Int.sub (ev env b) (ev env a)=_
    rw [DS2,nfL,Dmv,Dma,B4s,B4s,Cwv,Cwv];ring
  | lt a b=>
    show Int.sub (Int.sub (ev env b) (ev env a)) 1=_
    rw [DS2,DS2,nfL,Dmv,Dmv,Dma,LWf,B4s,B4s,Cwv,
      Cwv];ring
  | ge a b=>
    show Int.sub (ev env a) (ev env b)=_
    rw [DS2,nfL,Dmv,Dma,B4s,B4s,Cwv,Cwv];ring
  | gt a b=>
    show Int.sub (Int.sub (ev env a) (ev env b)) 1=_
    rw [DS2,DS2,nfL,Dmv,Dmv,Dma,LWf,B4s,B4s,Cwv,
      Cwv];ring
  | eq a b=>
    show Int.sub (ev env b) (ev env a)=_
    rw [DS2,nfL,Dmv,Dma,B4s,B4s,Cwv,Cwv];ring
theorem Orn (r:R):bnd (rn r) (nfL r):=by
  have h1:bnd 1 [-1]:=by simp [bnd]
  cases r with
  | le a b=>
    have:=Dz1 (CxM b) (DzV (-1) (CxM a))
    exact FE9 (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp)<;>omega) this
  | lt a b=>
    have:=Dz1 (Dz1 (CxM b) (DzV (-1) (CxM a))) h1
    exact FE9 (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp)<;>omega) this
  | ge a b=>
    have:=Dz1 (CxM a) (DzV (-1) (CxM b))
    exact FE9 (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp)<;>omega) this
  | gt a b=>
    have:=Dz1 (Dz1 (CxM a) (DzV (-1) (CxM b))) h1
    exact FE9 (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp)<;>omega) this
  | eq a b=>
    have:=Dz1 (CxM b) (DzV (-1) (CxM a))
    exact FE9 (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp)<;>omega) this
theorem OgS (r:R) (h:EOV env r):0<=val env r/\ (isEq r=true ->val env r=0):=by
  cases r with
  | le a b=>
    have h':den env a<=den env b:=h
    refine ⟨?_,fun he=>absurd (show false=true from he) Bool.false_ne_true⟩
    show 0<=Int.sub (ev env b) (ev env a)
    rw [DS2,B4s,B4s];omega
  | lt a b=>
    have h':den env a<den env b:=h
    refine ⟨?_,fun he=>absurd (show false=true from he) Bool.false_ne_true⟩
    show 0<=Int.sub (Int.sub (ev env b) (ev env a)) 1
    rw [DS2,DS2,B4s,B4s];omega
  | ge a b=>
    have h':den env a>=den env b:=h
    refine ⟨?_,fun he=>absurd (show false=true from he) Bool.false_ne_true⟩
    show 0<=Int.sub (ev env a) (ev env b)
    rw [DS2,B4s,B4s];omega
  | gt a b=>
    have h':den env a>den env b:=h
    refine ⟨?_,fun he=>absurd (show false=true from he) Bool.false_ne_true⟩
    show 0<=Int.sub (Int.sub (ev env a) (ev env b)) 1
    rw [DS2,DS2,B4s,B4s];omega
  | eq a b=>
    have h':den env a=den env b:=h
    have hv:val env (.eq a b)=0:=by
      show Int.sub (ev env b) (ev env a)=0
      rw [DS2,B4s,B4s];omega
    exact ⟨by rw [hv],fun _=>hv⟩
def DQL:List R ->List Int ->List Int
  | r::rs,w::ws=>BC0 (DQL rs ws) (BBt w (nfL r))
  | _,_=>[]
theorem OuE (ws:List Int):run env [] ws=(0,0,true):=rfl
theorem Sj8 (r:R) (rs:List R):run env (r::rs) []=(0,0,true):=rfl
theorem Jh0 (r:R) (rs:List R) (w:Int) (ws:List Int):
    run env (r::rs) (w::ws)=
      (Int.add (run env rs ws).1 (Int.mul w (val env r)),
        Nat.add (run env rs ws).2.1 (Nat.mul w.natAbs (rn r)),
        (isEq r || decide (0<=w)) && (run env rs ws).2.2):=rfl
theorem LSV:∀ (rs:List R) (ws:List Int),(run env rs ws).1=dot (DQL rs ws) (1::env)
  | [],ws=>by rw [OuE];cases ws<;>simp [DQL,dot]
  | r::rs,[]=>by rw [Sj8];simp [DQL,dot]
  | r::rs,w::ws=>by
    rw [Jh0,DQL,Dmv,Dma, <-LSV rs ws, <-val_eq];rfl
theorem LSU:∀ (rs:List R) (ws:List Int),bnd (run env rs ws).2.1 (DQL rs ws)
  | [],ws=>by cases ws<;>simp [DQL,bnd]
  | r::rs,[]=>by simp [DQL,bnd]
  | r::rs,w::ws=>by
    rw [Jh0,DQL]
    exact Dz1 (LSU rs ws) (DzV w (Orn r))
theorem Okq (r:R) (rs:List R):All env (r::rs)=(EOV env r/\ All env rs):=rfl
theorem LHo (K3:List Int):∀ (rs:List R) (ws:List Int),All env rs ->
    (run K3 rs ws).2.2=true ->0<=dot (DQL rs ws) (1::env)
  | [],ws,_,_=>by cases ws<;>simp [DQL,dot]
  | r::rs,[],_,_=>by simp [DQL,dot]
  | r::rs,w::ws,h,RI=>by
    rw [Okq] at h
    rw [Jh0] at RI
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at RI
    have ih:=LHo K3 rs ws h.2 RI.2
    have hv:=OgS env r h.1
    rw [DQL,Dmv,Dma, <-val_eq]
    rcases RI.1 with he | hw
    . rw [hv.2 he];omega
    . have:=Int.mul_nonneg hw hv.1;omega
def BiT (B:Int):Nat ->Int ->List Int
  | 0,_=>[]
  | n+1,p=>p::BiT B n (p*B)
theorem Oeg (B p x:Int) (l:List Int):
    FKa B p (x::l)=(decide (x=p) && FKa B (Int.mul p B) l):=rfl
theorem LKF (B:Int):∀ (l:List Int) (p:Int),FKa B p l=true ->l=BiT B l.length p
  | [],p,_=>rfl
  | x::l,p,h=>by
    rw [Oeg] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have ih:=LKF B l _ h.2
    rw [List.length_cons,BiT,h.1]
    exact congrArg (List.cons p) ih
theorem Jmd (B:Int):∀ (n:Nat) (g:List Int) (p q:Int),
    dot g (BiT B n (p*q))=p*dot g (BiT B n q)
  | 0,g,p,q=>by cases g<;>simp [BiT,dot]
  | n+1,[],p,q=>by simp [BiT,dot]
  | n+1,x::g,p,q=>by
    rw [BiT,BiT,dot,dot,mul_assoc,Jmd B n g p (q*B)];ring
theorem M7I (B h a:Int) (M:Nat) (hB:2*(M:Int)<B) (ha:a.natAbs<=M)
    (hs:(a+B*h).natAbs<=M):h=0:=by
  rcases lt_trichotomy h 0 with hl | he | hg
  . have:B*h<= -B:=by nlinarith
    omega
  . exact he
  . have:B<=B*h:=by nlinarith
    omega
theorem MxS (B:Int) (M:Nat) (hB:2*(M:Int)<B):
    ∀ (n:Nat) (g:List Int),bnd M g ->dot g (BiT B n 1)=0 ->
      ∀ e:List Int,e.length=n ->dot g e=0
  | 0,g,_,_,e,he=>by
    rw [List.length_eq_zero_iff] at he;subst he;cases g<;>rfl
  | n+1,[],_,_,e,_=>by cases e<;>rfl
  | n+1,a::g,hb,h0,e,he=>by
    rw [EqI] at hb
    rw [BiT,dot,mul_one,show (1:Int)*B=B*1 by ring,Jmd] at h0
    have hz:=M7I B (dot g (BiT B n 1)) a M hB hb.1 (by rw [h0];simp)
    rw [hz] at h0
    have ha:a=0:=by simpa using h0
    cases e with
    | nil=>simp at he
    | cons x e=>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at he
      rw [dot,ha,MxS B M hB n g hb.2 hz e he];simp
theorem O0v (B V:Int) (m:Nat) (ok:Bool):
    fin B (V,m,ok)=(ok && decide (V<0) && decide (Int.neg V<=(m:Int)) && decide (2*(m:Int)<B)):=
  rfl
theorem LIK (K3:List Int) (B:Int) (rs:List R) (ws:List Int):
    GXz K3 B rs ws=(FKa B B K3 && fin B (run K3 rs ws)):=rfl
end Sound
theorem Ot1 (env K3:List Int) (B:Int) (rs:List R) (ws:List Int) (h:All env rs)
    (hlen:env.length=K3.length) (hc:GXz K3 B rs ws=true):False:=by
  rw [LIK] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hgeo,CZN⟩:=hc
  have hV:=LSV K3 rs ws
  have hM:=LSU K3 rs ws
  have RI:=LHo env K3 rs ws h
  generalize hr:run K3 rs ws=t at CZN hV hM RI
  obtain ⟨V,m,ok⟩:=t
  rw [O0v] at CZN
  simp only [Bool.and_eq_true,decide_eq_true_eq] at CZN
  obtain ⟨⟨⟨hok',Aum⟩,hVm⟩,hB⟩:=CZN
  have h0:=RI hok'
  simp only at hV hM
  have M9: -V<=(m:Int):=hVm
  have Lx:=LKF B K3 B hgeo
  generalize hf:DQL rs ws=f at hV hM h0
  cases f with
  | nil=>simp only [dot] at hV;omega
  | cons c g=>
    rw [EqI] at hM
    have L7:V=c+dot g K3:=by rw [hV,dot,mul_one]
    have hmul:=Jmd B K3.length g B 1
    rw [mul_one] at hmul
    have M5:dot g K3=B*dot g (BiT B K3.length 1):=by
      rw [<-hmul];exact congrArg (dot g) Lx
    rw [M5] at L7
    have hz:=M7I B (dot g (BiT B K3.length 1)) c m hB hM.1 (by rw [<-L7];omega)
    have hzero:=MxS B m hB K3.length g hM.2 hz env hlen
    rw [dot,mul_one,hzero,add_zero] at h0
    rw [hz,mul_zero,add_zero] at L7
    omega
theorem Sfu (env K3:List Int) (B:Int) (rs:List R) (ws:List Int) (h:All env rs)
    (hlen:env.length=K3.length) (hc:GXz K3 B rs ws=true):False:=
  Ot1 env K3 B rs ws h hlen hc
noncomputable def D1I (B:Int) (n:Nat) (p:Int):List Int:=
  @Nat.rec (fun _=>Int ->List Int) (fun _=>[]) (fun _ ih p=>p::ih (Int.mul p B)) n p
theorem My6 (B:Int):∀ (n:Nat) (p:Int),(D1I B n p).length=n
  | 0,_=>rfl
  | n+1,p=>by
    show (p::D1I B n (Int.mul p B)).length=n+1
    rw [List.length_cons,My6 B n]
theorem Msc (env:List Int) (N:Nat) (B:Int) (rs:List R) (ws:List Int)
    (h:All env rs) (hlen:env.length=N)
    (hc:GXz (D1I B N B) B rs ws=true):False:=
  Sfu env (D1I B N B) B rs ws h (by rw [My6];exact hlen) hc
structure C where
  rs:List R
  ws:List Int
def bb (n:Nat):Int:=
  if n<=10 then 2147483648 else if 22<=n then 33554432 else 72057594037927936
section FastOKC
private abbrev Kj:=Nat ->Int
private abbrev L6:=Kj ->Int
private def LI (x:Kj):Kj:=fun i=>x (i+1)
private noncomputable def K6 (env:List Int):Kj
  | 0=>1
  | i+1=>get env i
private inductive BdA (B:Int):Int ->Int ->L6 ->Prop
  | done {r:Int} (h:0<=r):BdA B 0 r (fun _=>0)
  | put {p r:Int} {f:L6} (a:Int) (ha: |a| <=r) (h:BdA B p r f):
      BdA B (a+B*p) r (fun x=>a*x 0+f (LI x))
private theorem BdA.weaken {B p r s f} (u:BdA B p r f) (h:r<=s):BdA B p s f:=by
  induction u with
  | done hn=>exact .done (hn.trans h)
  | put a ha _ ih=>exact .put a (ha.trans h) (ih h)
private theorem BdA.total {B p q r t f g} (u:BdA B p r f) (v:BdA B q t g):
    BdA B (p+q) (r+t) (fun x=>f x+g x):=by
  induction u generalizing q g t with
  | done h=>
    simp only [zero_add]
    exact v.weaken (le_add_of_nonneg_left h)
  | @put p r f a ha u ih=>
    cases v with
    | done ht=>
      simp only [add_zero]
      exact (BdA.put a ha u).weaken (le_add_of_nonneg_right ht)
    | @put q t g b hb v=>
      have h:=BdA.put (a+b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v)
      rw [show a+B*p+(b+B*q)=a+b+B*(p+q) by ring]
      convert h using 1
      funext x;ring
private theorem BdA.scale {B p r f} (k:Int) (u:BdA B p r f):
    BdA B (k*p) (|k| *r) (fun x=>k*f x):=by
  induction u with
  | done h=>
    simp only [mul_zero]
    exact .done (mul_nonneg (abs_nonneg _) h)
  | @put p r f a ha _ ih=>
    have h:=BdA.put (k*a) (by rw [abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
    rw [show k*(a+B*p)=k*a+B*(k*p) by ring]
    convert h using 1
    funext x;ring
private theorem BdA.zero {B p r f} (u:BdA B p r f) (hB:0<B) (bound:r<B)
    (bal:p=0) (x:Kj):f x=0:=by
  induction u generalizing x with
  | done=>rfl
  | @put p r f a ha _ ih=>
    have t:=abs_lt.mp (lt_of_le_of_lt ha bound)
    have z:a=0/\ p=0:=by
      have h1:B*p= -a:=by linarith
      have h2:p=0:=by
        by_contra hp
        rcases lt_or_gt_of_ne hp with hlt | hgt
        . nlinarith
        . nlinarith
      subst h2;exact ⟨by linarith,rfl⟩
    simp only [z.1,zero_mul,zero_add]
    exact ih bound z.2 _
private theorem BdA.atom (B c:Int):BdA B c |c| (fun x=>c*x 0):=by
  simpa using BdA.put (B:=B) c le_rfl (.done (abs_nonneg _))
private theorem BdA.coeff (B:Int):∀ i:Nat,BdA B (B ^ i) 1 (fun x=>x i)
  | 0=>by
    have a:=BdA.put (B:=B) 1 (show |(1:Int)| <=1 by decide) (.done (by decide))
    simpa using a
  | i+1=>by
    have a:=BdA.put (B:=B) 0 (show |(0:Int)| <=1 by decide) (BdA.coeff B i)
    simpa [LI,pow_succ'] using a
private structure ZN3 where
  p:Nat
  n:Nat
  r:Nat
private noncomputable def K2 (sh:Nat) (e:E):ZN3:=
  @E.rec (fun _=>ZN3)
    (fun i=>⟨Nat.shiftLeft 1 (Nat.mul sh (Nat.succ i)),0,1⟩)
    (fun c=>@Int.casesOn (fun _=>ZN3) c
      (fun m=>⟨m,0,m⟩)
      (fun m=>let m':=Nat.succ m;⟨0,m',m'⟩))
    (fun _ _ a b=>@ZN3.casesOn (fun _=>ZN3) a fun ap an ar=>
      @ZN3.casesOn (fun _=>ZN3) b fun bp bn br=>
        ⟨Nat.add ap bp,Nat.add an bn,Nat.add ar br⟩)
    (fun _ _ a b=>@ZN3.casesOn (fun _=>ZN3) a fun ap an ar=>
      @ZN3.casesOn (fun _=>ZN3) b fun bp bn br=>
        ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩)
    (fun c _ a=>@Int.casesOn (fun _=>ZN3) c
      (fun m=>@ZN3.casesOn (fun _=>ZN3) a fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let m':=Nat.succ m;@ZN3.casesOn (fun _=>ZN3) a fun ap an ar=>⟨Nat.mul m' an,Nat.mul m' ap,Nat.mul m' ar⟩))
    (fun _ c a=>@Int.casesOn (fun _=>ZN3) c
      (fun m=>@ZN3.casesOn (fun _=>ZN3) a fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let m':=Nat.succ m;@ZN3.casesOn (fun _=>ZN3) a fun ap an ar=>⟨Nat.mul m' an,Nat.mul m' ap,Nat.mul m' ar⟩))
    (fun _ a=>@ZN3.casesOn (fun _=>ZN3) a fun ap an ar=>⟨an,ap,ar⟩)
    e
private noncomputable def K5 (sh:Nat) (r:R):ZN3:=
  @R.casesOn (fun _=>ZN3) r
    (fun a b=>@ZN3.casesOn (fun _=>ZN3) (K2 sh a) fun ap an ar=>
      @ZN3.casesOn (fun _=>ZN3) (K2 sh b) fun bp bn br=>
        ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩)
    (fun a b=>@ZN3.casesOn (fun _=>ZN3) (K2 sh a) fun ap an ar=>
      @ZN3.casesOn (fun _=>ZN3) (K2 sh b) fun bp bn br=>
        ⟨Nat.succ (Nat.add ap bn),Nat.add an bp,Nat.succ (Nat.add ar br)⟩)
    (fun a b=>@ZN3.casesOn (fun _=>ZN3) (K2 sh a) fun ap an ar=>
      @ZN3.casesOn (fun _=>ZN3) (K2 sh b) fun bp bn br=>
        ⟨Nat.add bp an,Nat.add bn ap,Nat.add ar br⟩)
    (fun a b=>@ZN3.casesOn (fun _=>ZN3) (K2 sh a) fun ap an ar=>
      @ZN3.casesOn (fun _=>ZN3) (K2 sh b) fun bp bn br=>
        ⟨Nat.succ (Nat.add bp an),Nat.add bn ap,Nat.succ (Nat.add ar br)⟩)
    (fun a b=>@ZN3.casesOn (fun _=>ZN3) (K2 sh a) fun ap an ar=>
      @ZN3.casesOn (fun _=>ZN3) (K2 sh b) fun bp bn br=>
        ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩)
private def K7 (env:List Int) (B v rad:Int):Prop:=
  ∃ f:L6,BdA B v rad f/\ f (K6 env)<=0
private theorem Lw (sh i:Nat):K2 sh (.v i)=⟨Nat.shiftLeft 1 (Nat.mul sh (Nat.succ i)),0,1⟩:=rfl
private theorem Ls (sh:Nat) (c:Int):K2 sh (.k c)=@Int.casesOn (fun _=>ZN3) c (fun m=>⟨m,0,m⟩) (fun m=>let m':=Nat.succ m;⟨0,m',m'⟩):=rfl
private theorem Lg (sh:Nat) (a b:E):K2 sh (.add a b)=
    @ZN3.casesOn (fun _=>ZN3) (K2 sh a) (fun ap an ar=>
      @ZN3.casesOn (fun _=>ZN3) (K2 sh b) fun bp bn br=>⟨Nat.add ap bp,Nat.add an bn,Nat.add ar br⟩):=rfl
private theorem Lq (sh:Nat) (a b:E):K2 sh (.sub a b)=
    @ZN3.casesOn (fun _=>ZN3) (K2 sh a) (fun ap an ar=>
      @ZN3.casesOn (fun _=>ZN3) (K2 sh b) fun bp bn br=>⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩):=rfl
private theorem Ln (sh:Nat) (c:Int) (a:E):K2 sh (.mul c a)=
    @Int.casesOn (fun _=>ZN3) c
      (fun m=>@ZN3.casesOn (fun _=>ZN3) (K2 sh a) fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let m':=Nat.succ m;@ZN3.casesOn (fun _=>ZN3) (K2 sh a) fun ap an ar=>⟨Nat.mul m' an,Nat.mul m' ap,Nat.mul m' ar⟩):=rfl
private theorem LL (sh:Nat) (a:E) (c:Int):K2 sh (.mulr a c)=
    @Int.casesOn (fun _=>ZN3) c
      (fun m=>@ZN3.casesOn (fun _=>ZN3) (K2 sh a) fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let m':=Nat.succ m;@ZN3.casesOn (fun _=>ZN3) (K2 sh a) fun ap an ar=>⟨Nat.mul m' an,Nat.mul m' ap,Nat.mul m' ar⟩):=rfl
private theorem Lo (sh:Nat) (a:E):K2 sh (.neg a)=
    @ZN3.casesOn (fun _=>ZN3) (K2 sh a) (fun ap an ar=>⟨an,ap,ar⟩):=rfl
private theorem K4 (env:List Int) (sh:Nat):∀ e:E,
    ∃ f:L6,BdA ((2:Int) ^ sh) ((K2 sh e).p -(K2 sh e).n) (K2 sh e).r f/\
      f (K6 env)=den env e
  | .v i=>by
    rw [Lw]
    refine ⟨fun x=>x (i+1),?_,rfl⟩
    change BdA ((2:Int) ^ sh) (((1<<<(sh*(i+1)):Nat):Int) -(0:Nat)) (1:Nat) _
    rw [Nat.shiftLeft_eq,one_mul,Nat.cast_zero,sub_zero,Nat.cast_one,Nat.cast_pow,pow_mul]
    exact BdA.coeff ((2:Int) ^ sh) (i+1)
  | .k c=>by
    rw [Ls]
    cases c with
    | ofNat m=>
      refine ⟨fun x=>(m:Int)*x 0,?_,by simp [den,K6]⟩
      change BdA ((2:Int) ^ sh) ((m:Int) -(0:Nat)) (m:Nat) _
      simpa using BdA.atom ((2:Int) ^ sh) (m:Int)
    | negSucc m=>
      refine ⟨fun x=>(Int.negSucc m)*x 0,?_,by simp [den,K6]⟩
      change BdA ((2:Int) ^ sh) ((0:Nat) -((Nat.succ m:Nat):Int)) ((Nat.succ m:Nat):Int) _
      have h:=BdA.atom ((2:Int) ^ sh) (Int.negSucc m)
      rw [abs_of_neg (Int.negSucc_lt_zero m)] at h
      convert h using 1
      . rw [Int.negSucc_eq];push_cast;ring
      . rw [Int.negSucc_eq];push_cast;ring
  | .add a b=>by
    obtain ⟨fa,hfa,eva⟩:=K4 env sh a
    obtain ⟨fb,hfb,evb⟩:=K4 env sh b
    rw [Lg]
    cases h1:K2 sh a with | mk ap an ar=>
    cases h2:K2 sh b with | mk bp bn br=>
    rw [h1] at hfa;rw [h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>fa x+fb x,?_,by simp [den,eva,evb]⟩
    convert hfa.total hfb using 1<;>simp only [Nat.add_eq,Nat.cast_add]<;>ring
  | .sub a b=>by
    obtain ⟨fa,hfa,eva⟩:=K4 env sh a
    obtain ⟨fb,hfb,evb⟩:=K4 env sh b
    rw [Lq]
    cases h1:K2 sh a with | mk ap an ar=>
    cases h2:K2 sh b with | mk bp bn br=>
    rw [h1] at hfa;rw [h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>fa x+(-1)*fb x,?_,by simp [den,eva,evb];ring⟩
    convert hfa.total (hfb.scale (-1)) using 1<;>simp only [Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul]<;>ring
  | .mul c a=>by
    obtain ⟨fa,hfa,eva⟩:=K4 env sh a
    rw [Ln]
    cases h1:K2 sh a with | mk ap an ar=>
    rw [h1] at hfa;dsimp only at hfa
    cases c with
    | ofNat m=>
      dsimp only
      refine ⟨fun x=>(m:Int)*fa x,?_,by simp [den,eva]⟩
      convert hfa.scale (m:Int) using 1
      . simp only [Nat.mul_eq,Nat.cast_mul];ring
      . simp only [Nat.mul_eq,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg m)]
    | negSucc m=>
      dsimp only
      refine ⟨fun x=>Int.negSucc m*fa x,?_,by simp [den,eva]⟩
      convert hfa.scale (Int.negSucc m) using 1
      . simp only [Nat.mul_eq,Nat.cast_mul,Int.negSucc_eq];push_cast;ring
      . rw [abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq];simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  | .mulr a c=>by
    obtain ⟨fa,hfa,eva⟩:=K4 env sh a
    rw [LL]
    cases h1:K2 sh a with | mk ap an ar=>
    rw [h1] at hfa;dsimp only at hfa
    cases c with
    | ofNat m=>
      dsimp only
      refine ⟨fun x=>(m:Int)*fa x,?_,by simp [den,eva,mul_comm]⟩
      convert hfa.scale (m:Int) using 1
      . simp only [Nat.mul_eq,Nat.cast_mul];ring
      . simp only [Nat.mul_eq,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg m)]
    | negSucc m=>
      dsimp only
      refine ⟨fun x=>Int.negSucc m*fa x,?_,by simp [den,eva,mul_comm]⟩
      convert hfa.scale (Int.negSucc m) using 1
      . simp only [Nat.mul_eq,Nat.cast_mul,Int.negSucc_eq];push_cast;ring
      . rw [abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq];simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  | .neg a=>by
    obtain ⟨fa,hfa,eva⟩:=K4 env sh a
    rw [Lo]
    cases h1:K2 sh a with | mk ap an ar=>
    rw [h1] at hfa;dsimp only at hfa ⊢
    refine ⟨fun x=>(-1)*fa x,?_,by simp [den,eva]⟩
    convert hfa.scale (-1) using 1<;>simp [abs_neg,abs_one]<;>ring
private theorem LR {env:List Int} {sh:Nat} {r:R} (hr:EOV env r):
    K7 env ((2:Int) ^ sh) ((K5 sh r).p -(K5 sh r).n) (K5 sh r).r:=by
  cases r with
  | le a b=>
    obtain ⟨fa,hfa,eva⟩:=K4 env sh a;obtain ⟨fb,hfb,evb⟩:=K4 env sh b
    dsimp only [K5];cases h1:K2 sh a;cases h2:K2 sh b
    rw [h1] at hfa;rw [h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>fa x+(-1)*fb x,?_,?_⟩
    . convert hfa.total (hfb.scale (-1)) using 1<;>simp only [Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul]<;>ring
    . change den env a<=den env b at hr;linarith
  | lt a b=>
    obtain ⟨fa,hfa,eva⟩:=K4 env sh a;obtain ⟨fb,hfb,evb⟩:=K4 env sh b
    dsimp only [K5];cases h1:K2 sh a;cases h2:K2 sh b
    rw [h1] at hfa;rw [h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>(fa x+(-1)*fb x)+1*x 0,?_,?_⟩
    . convert (hfa.total (hfb.scale (-1))).total (BdA.atom ((2:Int) ^ sh) 1) using 1
      . simp only [Nat.succ_eq_add_one,Nat.add_eq,Nat.cast_add,Nat.cast_one];ring
      . have h1a: |(1:Int)| =1:=by decide
        simp only [Nat.succ_eq_add_one,Nat.add_eq,Nat.cast_add,Nat.cast_one,abs_neg,abs_one,one_mul,h1a];try ring
    . simp only [K6,eva,evb];change den env a<den env b at hr;omega
  | ge a b=>
    obtain ⟨fa,hfa,eva⟩:=K4 env sh a;obtain ⟨fb,hfb,evb⟩:=K4 env sh b
    dsimp only [K5];cases h1:K2 sh a;cases h2:K2 sh b
    rw [h1] at hfa;rw [h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>fb x+(-1)*fa x,?_,?_⟩
    . convert hfb.total (hfa.scale (-1)) using 1<;>simp only [Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul]<;>ring
    . change den env a>=den env b at hr;linarith
  | gt a b=>
    obtain ⟨fa,hfa,eva⟩:=K4 env sh a;obtain ⟨fb,hfb,evb⟩:=K4 env sh b
    dsimp only [K5];cases h1:K2 sh a;cases h2:K2 sh b
    rw [h1] at hfa;rw [h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>(fb x+(-1)*fa x)+1*x 0,?_,?_⟩
    . convert (hfb.total (hfa.scale (-1))).total (BdA.atom ((2:Int) ^ sh) 1) using 1
      . simp only [Nat.succ_eq_add_one,Nat.add_eq,Nat.cast_add,Nat.cast_one];ring
      . have h1a: |(1:Int)| =1:=by decide
        simp only [Nat.succ_eq_add_one,Nat.add_eq,Nat.cast_add,Nat.cast_one,abs_neg,abs_one,one_mul,h1a];try ring
    . simp only [K6,eva,evb];change den env a>den env b at hr;omega
  | eq a b=>
    obtain ⟨fa,hfa,eva⟩:=K4 env sh a;obtain ⟨fb,hfb,evb⟩:=K4 env sh b
    dsimp only [K5];cases h1:K2 sh a;cases h2:K2 sh b
    rw [h1] at hfa;rw [h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>fa x+(-1)*fb x,?_,?_⟩
    . convert hfa.total (hfb.scale (-1)) using 1<;>simp only [Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul]<;>ring
    . change den env a=den env b at hr;linarith
private theorem LP {env:List Int} {sh:Nat} {r:R} (hr:EOV env r) (heq:isEq r=true):
    K7 env ((2:Int) ^ sh) ((K5 sh r).n -(K5 sh r).p) (K5 sh r).r:=by
  cases r with
  | le _ _ | lt _ _ | ge _ _ | gt _ _=>cases heq
  | eq a b=>
    obtain ⟨fa,hfa,eva⟩:=K4 env sh a;obtain ⟨fb,hfb,evb⟩:=K4 env sh b
    dsimp only [K5];cases h1:K2 sh a;cases h2:K2 sh b
    rw [h1] at hfa;rw [h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>fb x+(-1)*fa x,?_,?_⟩
    . convert hfb.total (hfa.scale (-1)) using 1<;>simp only [Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul]<;>ring
    . change den env a=den env b at hr;linarith
private theorem L9 {env:List Int} {B:Int} {p neg rad k rp rn rr:Nat}
    (hc:K7 env B ((p:Int) -neg) rad) (hr:K7 env B ((rp:Int) -rn) rr):
    K7 env B (((Nat.add p (Nat.mul k rp):Nat):Int) -(Nat.add neg (Nat.mul k rn):Nat))
      (Nat.add rad (Nat.mul k rr):Nat):=by
  obtain ⟨fc,hfc,ufc⟩:=hc;obtain ⟨fr,hfr,ufr⟩:=hr
  refine ⟨fun x=>fc x+(k:Int)*fr x,?_,?_⟩
  . convert hfc.total (hfr.scale (k:Int)) using 1
    . simp only [Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul];ring
    . simp only [Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg k)]
  . exact add_nonpos ufc (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) ufr)
private def L5 (lim vp vn m:Nat):Bool:=
  Nat.ble (Nat.add vn 1) vp && Nat.ble (Nat.add m vp) (Nat.add vn lim)
private theorem L8 {env:List Int} {sh vp vn m:Nat}
    (hc:K7 env ((2:Int) ^ sh) ((vp:Int) -vn) m)
    (ho:L5 (Nat.sub (Nat.shiftLeft 1 sh) 1) vp vn m=true):False:=by
  have hB:(0:Int)<(2:Int) ^ sh:=by positivity
  have FRp:((Nat.sub (Nat.shiftLeft 1 sh) 1:Nat):Int)=(2:Int) ^ sh -1:=by
    have h1:1<=(1<<<sh:Nat):=by rw [Nat.shiftLeft_eq,one_mul];exact Nat.one_le_two_pow
    change (((1<<<sh) -1:Nat):Int)=(2:Int) ^ sh -1
    rw [Nat.cast_sub h1,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  obtain ⟨f,hf,uf⟩:=hc
  unfold L5 at ho
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at ho
  have AGG:(0:Int)<(vp:Int) -vn:=by omega
  have BVC:(m:Int)+ |(vp:Int) -vn| <(2:Int) ^ sh:=by rw [abs_of_pos AGG];omega
  have hz:=hf.total ((BdA.atom ((2:Int) ^ sh) ((vp:Int) -vn)).scale (-1))
  have hzero:=hz.zero hB (by simpa [abs_neg,abs_one] using BVC) (by ring) (K6 env)
  simp only [K6,mul_one] at hzero
  linarith
private noncomputable def K8 (sh lim:Nat) (rs:List R):List Int ->Nat ->Nat ->Nat ->Bool:=
  @List.rec R (fun _=>List Int ->Nat ->Nat ->Nat ->Bool)
    (fun _ vp vn m=>L5 lim vp vn m)
    (fun r _ ih ws vp vn m=>
      @List.casesOn Int (fun _=>Bool) ws (L5 lim vp vn m) fun w ws'=>
        @Int.casesOn (fun _=>Bool) w
          (fun k=>@Bool.casesOn (fun _=>Bool) (Nat.beq k 0)
            (@ZN3.casesOn (fun _=>Bool) (K5 sh r) fun rp rn rr=>
              ih ws' (Nat.add vp (Nat.mul k rp)) (Nat.add vn (Nat.mul k rn)) (Nat.add m (Nat.mul k rr)))
            (ih ws' vp vn m))
          (fun k=>@Bool.casesOn (fun _=>Bool) (isEq r) false
            (let k':=Nat.succ k
             @ZN3.casesOn (fun _=>Bool) (K5 sh r) fun rp rn rr=>
               ih ws' (Nat.add vp (Nat.mul k' rn)) (Nat.add vn (Nat.mul k' rp)) (Nat.add m (Nat.mul k' rr)))))
    rs
private theorem K9 {env:List Int} {sh:Nat}:
    ∀ (rs:List R) (ws:List Int) (vp vn m:Nat),
      All env rs ->K7 env ((2:Int) ^ sh) ((vp:Int) -vn) m ->
      K8 sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws vp vn m=true ->False
  | [],_,vp,vn,m,_,hc,RI=>L8 hc RI
  | _::_,[],vp,vn,m,_,hc,RI=>L8 hc RI
  | r::rs,w::ws,vp,vn,m,⟨hr,hrs⟩,hc,RI=>by
    cases w with
    | ofNat k=>
      change (@Bool.casesOn (fun _=>Bool) (Nat.beq k 0)
        (@ZN3.casesOn (fun _=>Bool) (K5 sh r) fun rp rn rr=>
          K8 sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws (Nat.add vp (Nat.mul k rp)) (Nat.add vn (Nat.mul k rn)) (Nat.add m (Nat.mul k rr)))
        (K8 sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws vp vn m))=true at RI
      cases hk:Nat.beq k 0 with
      | true=>rw [hk] at RI;exact K9 rs ws vp vn m hrs hc RI
      | false=>
        rw [hk] at RI
        have hvr:=LR (sh:=sh) hr
        cases hv:K5 sh r with
        | mk rp rn rr=>
          rw [hv] at RI hvr
          exact K9 rs ws _ _ _ hrs (L9 hc hvr) RI
    | negSucc k=>
      change (@Bool.casesOn (fun _=>Bool) (isEq r) false
        (let k':=Nat.succ k
         @ZN3.casesOn (fun _=>Bool) (K5 sh r) fun rp rn rr=>
           K8 sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws (Nat.add vp (Nat.mul k' rn)) (Nat.add vn (Nat.mul k' rp)) (Nat.add m (Nat.mul k' rr))))=true at RI
      cases heq:isEq r with
      | false=>rw [heq] at RI;cases RI
      | true=>
        rw [heq] at RI;dsimp only at RI
        have hvr:=LP (sh:=sh) hr heq
        cases hv:K5 sh r with
        | mk rp rn rr=>
          rw [hv] at RI hvr
          exact K9 rs ws _ _ _ hrs (L9 hc hvr) RI
def shB (n:Nat):Nat:=
  if n<=10 then 31 else if 22<=n then 25 else 56
noncomputable def okC (n:Nat) (c:C):Bool:=
  let sh:=shB n
  @C.casesOn (fun _=>Bool) c (fun rs ws=>K8 sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws 0 0 0)
noncomputable def BVE (n:Nat) (cs:List C):Bool:=
  @List.rec C (fun _=>Bool) true (fun c _ ih=>okC n c && ih) cs
def F1W:C:=⟨[.le (.k 1) (.k 0)],[1]⟩
@[reducible] noncomputable def ANx (cs:List C) (i:Nat):C:=
  @List.rec C (fun _=>Nat ->C) (fun _=>F1W)
    (fun c _ ih i=>@Nat.casesOn (fun _=>C) i c (fun j=>ih j)) cs i
theorem RWO (B:Int) (m:Nat):∀ p:Int,FKa B p (D1I B m p)=true:=by
  induction m with
  | zero=>intro p;rfl
  | succ m ih=>
    intro p
    show (decide (p=p) && FKa B (Int.mul p B) (D1I B m (Int.mul p B)))=true
    rw [ih];simp
theorem OoH (n:Nat):okC n F1W=true:=by
  unfold okC shB F1W
  split_ifs<;>rfl
theorem LKQ (n:Nat):∀ (cs:List C) (i:Nat),BVE n cs=true ->okC n (ANx cs i)=true
  | [],_,_=>OoH n
  | c::cs,i,h=>by
    have h':(okC n c && BVE n cs)=true:=h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero=>exact h'.1
    | succ j=>exact LKQ n cs j h'.2
theorem Ot2 (env:List Int) (n:Nat) (cs:List C) (h:BVE n cs=true) (i:Nat)
    (hs:All env (ANx cs i).rs) (M8:env.length=n):False:=by
  have hc:=LKQ n cs i h
  revert hs hc
  cases ANx cs i with
  | mk rs ws=>
    intro hs hc
    exact K9 rs ws 0 0 0 hs ⟨fun _=>0, .done le_rfl,le_rfl⟩ hc
def shW (k:Nat):Nat:=
  match k with
  | 0=>56
  | 1=>120
  | 2=>192
  | 3=>280
  | _=>400
noncomputable def Gzu (k:Nat) (c:C):Bool:=
  let sh:=shW k
  @C.casesOn (fun _=>Bool) c (fun rs ws=>K8 sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws 0 0 0)
noncomputable def AXm (k:Nat) (cs:List C):Bool:=
  @List.rec C (fun _=>Bool) true (fun c _ ih=>Gzu k c && ih) cs
theorem OjV (k:Nat):Gzu k F1W=true:=by
  unfold Gzu shW F1W
  rcases k with _ | _ | _ | _ | _<;>rfl
theorem LIy (k:Nat):∀ (cs:List C) (i:Nat),AXm k cs=true ->Gzu k (ANx cs i)=true
  | [],_,_=>OjV k
  | c::cs,i,h=>by
    have h':(Gzu k c && AXm k cs)=true:=h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero=>exact h'.1
    | succ j=>exact LIy k cs j h'.2
theorem Oor (env:List Int) (k:Nat) (cs:List C) (h:AXm k cs=true) (i:Nat)
    (hs:All env (ANx cs i).rs):False:=by
  have hc:=LIy k cs i h
  revert hs hc
  cases ANx cs i with
  | mk rs ws=>
    intro hs hc
    exact K9 rs ws 0 0 0 hs ⟨fun _=>0, .done le_rfl,le_rfl⟩ hc
end FastOKC
@[reducible] noncomputable def AOU (env:List Int) (rs:List R):Prop:=
  @List.rec R (fun _=>Prop) False (fun r _ ih=>EOV env r ->ih) rs
theorem GTU (env:List Int) (rs:List R) (LC:All env rs ->False):
    AOU env rs:=by
  induction rs with
  | nil=>exact LC True.intro
  | cons r rs ih=>
    change EOV env r ->AOU env rs
    exact fun h=>ih (fun ADd=>LC ⟨h,ADd⟩)
theorem B9I (env:List Int) (n:Nat) (cs:List C) (h:BVE n cs=true) (i:Nat)
    (hlen:env.length=n):AOU env (ANx cs i).rs:=
  GTU env _ (fun hs=>Ot2 env n cs h i hs hlen)
theorem AYZ (env:List Int) (k:Nat) (cs:List C) (h:AXm k cs=true) (i:Nat):
    AOU env (ANx cs i).rs:=
  GTU env _ (fun hs=>Oor env k cs h i hs)
theorem f1 {x0:Int} {cs:List C} (h:BVE 1 cs=true) (i:Nat):
    AOU [x0] (ANx cs i).rs:=
  B9I [x0] 1 cs h i rfl
theorem f2 {x0 x1:Int} {cs:List C} (h:BVE 2 cs=true) (i:Nat):
    AOU [x0,x1] (ANx cs i).rs:=
  B9I [x0,x1] 2 cs h i rfl
theorem f3 {x0 x1 x2:Int} {cs:List C} (h:BVE 3 cs=true) (i:Nat):
    AOU [x0,x1,x2] (ANx cs i).rs:=
  B9I [x0,x1,x2] 3 cs h i rfl
theorem f4 {x0 x1 x2 x3:Int} {cs:List C} (h:BVE 4 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3] 4 cs h i rfl
theorem f5 {x0 x1 x2 x3 x4:Int} {cs:List C} (h:BVE 5 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4] 5 cs h i rfl
theorem f6 {x0 x1 x2 x3 x4 x5:Int} {cs:List C} (h:BVE 6 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5] 6 cs h i rfl
theorem f7 {x0 x1 x2 x3 x4 x5 x6:Int} {cs:List C} (h:BVE 7 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6] 7 cs h i rfl
theorem f8 {x0 x1 x2 x3 x4 x5 x6 x7:Int} {cs:List C} (h:BVE 8 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7] 8 cs h i rfl
theorem f9 {x0 x1 x2 x3 x4 x5 x6 x7 x8:Int} {cs:List C} (h:BVE 9 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8] 9 cs h i rfl
theorem MX {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int} {cs:List C} (h:BVE 10 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] 10 cs h i rfl
theorem Pt {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW:Int} {cs:List C} (h:BVE 11 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW] 11 cs h i rfl
theorem ZO {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH:Int} {cs:List C} (h:BVE 12 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH] 12 cs h i rfl
theorem Mv {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS:Int} {cs:List C} (h:BVE 13 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS] 13 cs h i rfl
theorem Qf {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU:Int} {cs:List C} (h:BVE 14 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU] 14 cs h i rfl
theorem Rc {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp:Int} {cs:List C} (h:BVE 15 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp] 15 cs h i rfl
theorem TZ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN:Int} {cs:List C} (h:BVE 16 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN] 16 cs h i rfl
theorem OO {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La:Int} {cs:List C} (h:BVE 17 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La] 17 cs h i rfl
theorem W8 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku:Int} {cs:List C} (h:BVE 18 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku] 18 cs h i rfl
theorem MQ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV:Int} {cs:List C} (h:BVE 19 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV] 19 cs h i rfl
theorem Ko {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL:Int} {cs:List C} (h:BVE 20 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL] 20 cs h i rfl
theorem Om {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI:Int} {cs:List C} (h:BVE 21 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI] 21 cs h i rfl
theorem RF {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU:Int} {cs:List C} (h:BVE 22 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU] 22 cs h i rfl
theorem Uw {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ:Int} {cs:List C} (h:BVE 23 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ] 23 cs h i rfl
theorem VQ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD:Int} {cs:List C} (h:BVE 24 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ,MD] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ,MD] 24 cs h i rfl
theorem Xt {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq:Int} {cs:List C} (h:BVE 25 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ,MD,Mq] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ,MD,Mq] 25 cs h i rfl
theorem PA {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ:Int} {cs:List C} (h:BVE 26 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ,MD,Mq,NJ] (ANx cs i).rs:=
  B9I [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ,MD,Mq,NJ] 26 cs h i rfl
end ProximityPrize.SubmissionBinaryLower.FQ
