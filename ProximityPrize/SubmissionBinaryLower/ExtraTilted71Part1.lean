import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
open B6401Params
open B6401ContactKerD B6407IntSmallCerts
open B6410WeightedQuadratic (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402Moments B6402LocalMoments B6402SeedCoordinates B6402MixedDegree
open B6402FilteredJets (localWeight)
open B6407WeightedQuadratic (Model)
open B6410WeightedQuadratic (A mult mult_le)
open B6407HybridP64 (BadOn6407)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def slice38_0can:Plan:=⟨(10485748/1048575),(2615/256),2,6,8,4,7,10,0,78161047,10711030,1140821655,1000000000,2253000000000,(2439517792087/689033207642849280),⟨60763889,8680556,8680556,0,342287699,0,342287699,0⟩⟩
private theorem slice38_0can_ok68 : Valid slice38_0can ∧ Priced slice38_0can :=
  tested68_sound slice38_0can (by decide +kernel) (fastPoints68 slice38_0can ⟨0,0,0,342287699,342287699⟩ ⟨8680556,0,0,342287699,342287699⟩ (by decide +kernel))
theorem slice38_0can_cover:Covers 8 4 7 10 0 (10485748/1048575) (2615/256):=
  cover_leaf slice38_0can slice38_0can_ok68.1 slice38_0can_ok68.2
def slice38_1can:Plan:=⟨(2615/256),(2663/256),2,10,8,4,7,10,0,101400791,10907638,938594941,1000000000,3523857142272,(33091410133/4428846579843072),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem slice38_1can_ok68 : Valid slice38_1can ∧ Priced slice38_1can :=
  tested68_sound slice38_1can (by decide +kernel) (fastPoints68 slice38_1can ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem slice38_1can_cover:Covers 8 4 7 10 0 (2615/256) (2663/256):=
  cover_leaf slice38_1can slice38_1can_ok68.1 slice38_1can_ok68.2
def slice38_2can:Plan:=⟨(2663/256),(2711/256),2,10,8,4,7,10,0,101007575,11104246,934991886,1000000000,3523857142272,(33032943829/4411845233344512),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem slice38_2can_ok68 : Valid slice38_2can ∧ Priced slice38_2can :=
  tested68_sound slice38_2can (by decide +kernel) (fastPoints68 slice38_2can ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem slice38_2can_cover:Covers 8 4 7 10 0 (2663/256) (2711/256):=
  cover_leaf slice38_2can slice38_2can_ok68.1 slice38_2can_ok68.2
def slice38_3can:Plan:=⟨(2711/256),(1379/128),2,10,8,4,7,10,0,100622551,11296758,931416388,1000000000,3523857142272,(1052828091467/140639165346742272),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem slice38_3can_ok68 : Valid slice38_3can ∧ Priced slice38_3can :=
  tested68_sound slice38_3can (by decide +kernel) (fastPoints68 slice38_3can ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem slice38_3can_cover:Covers 8 4 7 10 0 (2711/256) (1379/128):=
  cover_leaf slice38_3can slice38_3can_ok68.1 slice38_3can_ok68.2
def slice38_4can:Plan:=⟨(1379/128),(5609/512),2,10,8,4,7,10,0,100241623,11487222,931416388,1000000000,3523857142272,(1051054871627/140639165346742272),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem slice38_4can_ok68 : Valid slice38_4can ∧ Priced slice38_4can :=
  tested68_sound slice38_4can (by decide +kernel) (fastPoints68 slice38_4can ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem slice38_4can_cover:Covers 8 4 7 10 0 (1379/128) (5609/512):=
  cover_leaf slice38_4can slice38_4can_ok68.1 slice38_4can_ok68.2
def slice38_5can:Plan:=⟨(5609/512),(713/64),2,10,8,4,7,10,0,99852505,11681781,927868132,1000000000,3520682537280,(1049243527337/140103396630724608),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem slice38_5can_ok68 : Valid slice38_5can ∧ Priced slice38_5can :=
  tested68_sound slice38_5can (by decide +kernel) (fastPoints68 slice38_5can ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_5can_cover:Covers 8 4 7 10 0 (5609/512) (713/64):=
  cover_leaf slice38_5can slice38_5can_ok68.1 slice38_5can_ok68.2
def slice38_6can:Plan:=⟨(713/64),(5805/512),2,10,8,4,7,10,0,99438809,11888629,924346808,1000000000,3520682537280,(1044987677311/139571694510538752),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem slice38_6can_ok68 : Valid slice38_6can ∧ Priced slice38_6can :=
  tested68_sound slice38_6can (by decide +kernel) (fastPoints68 slice38_6can ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_6can_cover:Covers 8 4 7 10 0 (713/64) (5805/512):=
  cover_leaf slice38_6can slice38_6can_ok68.1 slice38_6can_ok68.2
def slice38_7can:Plan:=⟨(5805/512),(5911/512),2,10,8,4,7,10,0,99004633,12105717,920852110,1000000000,3520682537280,(1043008268927/139044012781731840),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem slice38_7can_ok68 : Valid slice38_7can ∧ Priced slice38_7can :=
  tested68_sound slice38_7can (by decide +kernel) (fastPoints68 slice38_7can ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_7can_cover:Covers 8 4 7 10 0 (5805/512) (5911/512):=
  cover_leaf slice38_7can slice38_7can_ok68.1 slice38_7can_ok68.2
def slice38_8can:Plan:=⟨(5911/512),(1979/100),0,6,8,4,7,10,0,70898879,20751300,880887428,1000000000,1701857140672,(271116248539/118230709209923584),⟨0,0,0,0,0,148189485,0,14818949⟩⟩
private theorem slice38_8can_ok68 : Valid slice38_8can ∧ Priced slice38_8can :=
  tested68_sound slice38_8can (by decide +kernel) (fastPoints68 slice38_8can ⟨0,0,148189485,0,0⟩ ⟨0,0,148189485,0,0⟩ (by decide +kernel))
theorem slice38_8can_cover:Covers 8 4 7 10 0 (5911/512) (1979/100):=
  cover_leaf slice38_8can slice38_8can_ok68.1 slice38_8can_ok68.2
theorem coverX38_cover:Covers 8 4 7 10 0 (10485748/1048575) (1979/100):= (join (join (join slice38_0can_cover slice38_1can_cover) (join slice38_2can_cover slice38_3can_cover)) (join (join slice38_4can_cover slice38_5can_cover) (join slice38_6can_cover (join slice38_7can_cover slice38_8can_cover))))
def slice39_0can:Plan:=⟨(527/50),(2745/256),2,10,8,6,9,10,1,100729047,11243510,934991886,1000000000,3524124993472,(32991530197/4411845233344512),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_0can_ok68 : Valid slice39_0can ∧ Priced slice39_0can :=
  tested68_sound slice39_0can (by decide +kernel) (fastPoints68 slice39_0can ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem slice39_0can_cover:Covers 8 6 9 10 1 (527/50) (2745/256):=
  cover_leaf slice39_0can slice39_0can_ok68.1 slice39_0can_ok68.2
def slice39_1can:Plan:=⟨(2745/256),(5583/512),2,10,8,6,9,10,1,100348119,11433974,931416388,1000000000,3524124993472,(116838956723/15626573927415808),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_1can_ok68 : Valid slice39_1can ∧ Priced slice39_1can :=
  tested68_sound slice39_1can (by decide +kernel) (fastPoints68 slice39_1can ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem slice39_1can_cover:Covers 8 6 9 10 1 (2745/256) (5583/512):=
  cover_leaf slice39_1can slice39_1can_ok68.1 slice39_1can_ok68.2
def slice39_2can:Plan:=⟨(5583/512),(1419/128),2,10,8,6,9,10,1,99967193,11624437,927868132,1000000000,3521694439680,(1049777399977/140103396630724608),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem slice39_2can_ok68 : Valid slice39_2can ∧ Priced slice39_2can :=
  tested68_sound slice39_2can (by decide +kernel) (fastPoints68 slice39_2can ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem slice39_2can_cover:Covers 8 6 9 10 1 (5583/512) (1419/128):=
  cover_leaf slice39_2can slice39_2can_ok68.1 slice39_2can_ok68.2
def slice39_3can:Plan:=⟨(1419/128),(2887/256),2,10,8,6,9,10,1,99565785,11825141,924346808,1000000000,3524124991488,(348522186965/46523898170179584),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_3can_ok68 : Valid slice39_3can ∧ Priced slice39_3can :=
  tested68_sound slice39_3can (by decide +kernel) (fastPoints68 slice39_3can ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem slice39_3can_cover:Covers 8 6 9 10 1 (1419/128) (2887/256):=
  cover_leaf slice39_3can slice39_3can_ok68.1 slice39_3can_ok68.2
def slice39_4can:Plan:=⟨(2887/256),(5877/512),2,10,8,6,9,10,1,99143897,12036085,924346808,1000000000,3521694439680,(149091881929/19938813501505536),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem slice39_4can_ok68 : Valid slice39_4can ∧ Priced slice39_4can :=
  tested68_sound slice39_4can (by decide +kernel) (fastPoints68 slice39_4can ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem slice39_4can_cover:Covers 8 6 9 10 1 (2887/256) (5877/512):=
  cover_leaf slice39_4can slice39_4can_ok68.1 slice39_4can_ok68.2
def slice39_5can:Plan:=⟨(5877/512),(187/16),2,10,8,6,9,10,1,98705625,12255221,920852110,1000000000,3524124991488,(23147668699/3089866950705152),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_5can_ok68 : Valid slice39_5can ∧ Priced slice39_5can :=
  tested68_sound slice39_5can (by decide +kernel) (fastPoints68 slice39_5can ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem slice39_5can_cover:Covers 8 6 9 10 1 (5877/512) (187/16):=
  cover_leaf slice39_5can slice39_5can_ok68.1 slice39_5can_ok68.2
def slice39_6can:Plan:=⟨(187/16),(6095/512),2,10,8,6,9,10,1,98250969,12482549,917383738,1000000000,3524124991488,(2074615922425/277040612291641344),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_6can_ok68 : Valid slice39_6can ∧ Priced slice39_6can :=
  tested68_sound slice39_6can (by decide +kernel) (fastPoints68 slice39_6can ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem slice39_6can_cover:Covers 8 6 9 10 1 (187/16) (6095/512):=
  cover_leaf slice39_6can slice39_6can_ok68.1 slice39_6can_ok68.2
def slice39_7can:Plan:=⟨(6095/512),(6209/512),2,10,8,6,9,10,1,97784027,12716020,913941394,1000000000,3524124991488,(8281809969799/1104004236850495488),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_7can_ok68 : Valid slice39_7can ∧ Priced slice39_7can :=
  tested68_sound slice39_7can (by decide +kernel) (fastPoints68 slice39_7can ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_7can_cover:Covers 8 6 9 10 1 (6095/512) (6209/512):=
  cover_leaf slice39_7can slice39_7can_ok68.1 slice39_7can_ok68.2
def slice39_8can:Plan:=⟨(6209/512),(1581/128),2,10,8,6,9,10,1,97312987,12951540,910524788,1000000000,3524124991488,(229088804257/30552142083260416),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_8can_ok68 : Valid slice39_8can ∧ Priced slice39_8can :=
  tested68_sound slice39_8can (by decide +kernel) (fastPoints68 slice39_8can ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_8can_cover:Covers 8 6 9 10 1 (6209/512) (1581/128):=
  cover_leaf slice39_8can slice39_8can_ok68.1 slice39_8can_ok68.2
def slice39_9can:Plan:=⟨(1581/128),(6439/512),2,10,8,6,9,10,1,96841947,13187060,907133631,1000000000,3524124991488,(685895921891/91315061208907776),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_9can_ok68 : Valid slice39_9can ∧ Priced slice39_9can :=
  tested68_sound slice39_9can (by decide +kernel) (fastPoints68 slice39_9can ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_9can_cover:Covers 8 6 9 10 1 (1581/128) (6439/512):=
  cover_leaf slice39_9can slice39_9can_ok68.1 slice39_9can_ok68.2
def slice39_10can:Plan:=⟨(6439/512),(3281/256),1,8,8,6,9,10,1,77710269,13438964,1043106671,1000000000,2292999998848,(2047388580985/630015333494685696),⟨0,0,0,0,0,65104167,0,6510417⟩⟩
private theorem slice39_10can_ok68 : Valid slice39_10can ∧ Priced slice39_10can :=
  tested68_sound slice39_10can (by decide +kernel) (fastPoints68 slice39_10can ⟨0,0,65104167,0,0⟩ ⟨0,0,65104167,0,0⟩ (by decide +kernel))
theorem slice39_10can_cover:Covers 8 6 9 10 1 (6439/512) (3281/256):=
  cover_leaf slice39_10can slice39_10can_ok68.1 slice39_10can_ok68.2
def slice39_11can:Plan:=⟨(3281/256),(74448821/4194300),0,6,8,6,9,10,1,70898879,18612206,934991886,1000000000,1765874998656,(271116248539/125492486637355008),⟨0,0,0,0,0,129665799,0,12966580⟩⟩
private theorem slice39_11can_ok68 : Valid slice39_11can ∧ Priced slice39_11can :=
  tested68_sound slice39_11can (by decide +kernel) (fastPoints68 slice39_11can ⟨0,0,129665799,0,0⟩ ⟨0,0,129665799,0,0⟩ (by decide +kernel))
theorem slice39_11can_cover:Covers 8 6 9 10 1 (3281/256) (74448821/4194300):=
  cover_leaf slice39_11can slice39_11can_ok68.1 slice39_11can_ok68.2
theorem coverX39_cover:Covers 8 6 9 10 1 (527/50) (74448821/4194300):= (join (join (join slice39_0can_cover (join slice39_1can_cover slice39_2can_cover)) (join slice39_3can_cover (join slice39_4can_cover slice39_5can_cover))) (join (join slice39_6can_cover (join slice39_7can_cover slice39_8can_cover)) (join slice39_9can_cover (join slice39_10can_cover slice39_11can_cover))))
