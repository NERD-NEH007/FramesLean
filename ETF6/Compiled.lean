import ETF6.Part0
import ETF6.Part1
import ETF6.Part2
import ETF6.Part3
import ETF6.Part4
import ETF6.Part5
import ETF6.Part6
import ETF6.Part7
import ETF6.Part8
import ETF6.Part9
import ETF6.Part10
import ETF6.Part11

set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace ETF6
private theorem transport {M : Moment} {T : Targets} {t : ProofTree} {a b : List V}
    (h : check M T t b=true) (he : a=b) : check M T t a=true := he.symm ▸ h
def prefix0 : List V := [![1,1,0,0,0,1,0,0,0,0,0],![1,0,0,0,0,0,-1,1,0,0,0],![1,-1,1,0,0,0,0,0,0,0,0],![1,0,0,-1,1,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node0 : ProofTree := .pairs 2 chunk0 chunk1 chunk2
theorem atNode0 : check pairings triangleTargets node0 prefix0=true :=
  @checked_pairs pairings triangleTargets 2 prefix0 chunk0 chunk1 chunk2 (transport verified0 (by decide +kernel)) (transport verified1 (by decide +kernel)) (transport verified2 (by decide +kernel))

def prefix1 : List V := [![1,0,1,0,0,0,0,0,1,0,0],![1,0,0,0,0,1,0,0,0,1,0],![1,1,0,0,0,0,1,0,0,0,0],![1,0,0,0,0,-1,0,1,0,0,0],![1,-1,1,0,0,0,0,0,0,0,0],![1,0,0,-1,1,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node1 : ProofTree := .pairs 3 chunk4 chunk5 chunk6
theorem atNode1 : check pairings triangleTargets node1 prefix1=true :=
  @checked_pairs pairings triangleTargets 3 prefix1 chunk4 chunk5 chunk6 (transport verified4 (by decide +kernel)) (transport verified5 (by decide +kernel)) (transport verified6 (by decide +kernel))

def prefix2 : List V := [![1,1,0,0,0,0,1,0,0,0,0],![1,0,0,0,0,-1,0,1,0,0,0],![1,-1,1,0,0,0,0,0,0,0,0],![1,0,0,-1,1,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node2 : ProofTree := .pairs 2 chunk3 node1 chunk7
theorem atNode2 : check pairings triangleTargets node2 prefix2=true :=
  @checked_pairs pairings triangleTargets 2 prefix2 chunk3 node1 chunk7 (transport verified3 (by decide +kernel)) (transport atNode1 (by decide +kernel)) (transport verified7 (by decide +kernel))

def prefix3 : List V := [![1,1,0,0,0,0,0,1,0,0,0],![1,0,0,0,0,-1,1,0,0,0,0],![1,-1,1,0,0,0,0,0,0,0,0],![1,0,0,-1,1,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node3 : ProofTree := .pairs 2 chunk8 chunk9 chunk10
theorem atNode3 : check pairings triangleTargets node3 prefix3=true :=
  @checked_pairs pairings triangleTargets 2 prefix3 chunk8 chunk9 chunk10 (transport verified8 (by decide +kernel)) (transport verified9 (by decide +kernel)) (transport verified10 (by decide +kernel))

def prefix4 : List V := [![1,-1,1,0,0,0,0,0,0,0,0],![1,0,0,-1,1,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node4 : ProofTree := .pairs 1 node0 node2 node3
theorem atNode4 : check pairings triangleTargets node4 prefix4=true :=
  @checked_pairs pairings triangleTargets 1 prefix4 node0 node2 node3 (transport atNode0 (by decide +kernel)) (transport atNode2 (by decide +kernel)) (transport atNode3 (by decide +kernel))

def prefix5 : List V := [![1,0,1,0,0,0,0,0,0,1,0],![1,0,0,0,0,1,0,0,1,0,0],![1,1,0,0,0,1,0,0,0,0,0],![1,0,0,0,0,0,-1,1,0,0,0],![1,-1,0,1,0,0,0,0,0,0,0],![1,0,-1,0,1,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node5 : ProofTree := .pairs 3 chunk13 chunk14 chunk15
theorem atNode5 : check pairings triangleTargets node5 prefix5=true :=
  @checked_pairs pairings triangleTargets 3 prefix5 chunk13 chunk14 chunk15 (transport verified13 (by decide +kernel)) (transport verified14 (by decide +kernel)) (transport verified15 (by decide +kernel))

def prefix6 : List V := [![1,1,0,0,0,1,0,0,0,0,0],![1,0,0,0,0,0,-1,1,0,0,0],![1,-1,0,1,0,0,0,0,0,0,0],![1,0,-1,0,1,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node6 : ProofTree := .pairs 2 chunk11 chunk12 node5
theorem atNode6 : check pairings triangleTargets node6 prefix6=true :=
  @checked_pairs pairings triangleTargets 2 prefix6 chunk11 chunk12 node5 (transport verified11 (by decide +kernel)) (transport verified12 (by decide +kernel)) (transport atNode5 (by decide +kernel))

def prefix7 : List V := [![1,0,1,0,0,0,0,0,1,0,0],![1,0,0,0,0,1,0,0,0,1,0],![1,1,0,0,0,0,1,0,0,0,0],![1,0,0,0,0,-1,0,1,0,0,0],![1,-1,0,1,0,0,0,0,0,0,0],![1,0,-1,0,1,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node7 : ProofTree := .pairs 3 chunk17 chunk18 chunk19
theorem atNode7 : check pairings triangleTargets node7 prefix7=true :=
  @checked_pairs pairings triangleTargets 3 prefix7 chunk17 chunk18 chunk19 (transport verified17 (by decide +kernel)) (transport verified18 (by decide +kernel)) (transport verified19 (by decide +kernel))

def prefix8 : List V := [![1,0,1,0,0,0,0,0,0,1,0],![1,0,0,0,0,1,0,0,1,0,0],![1,1,0,0,0,0,1,0,0,0,0],![1,0,0,0,0,-1,0,1,0,0,0],![1,-1,0,1,0,0,0,0,0,0,0],![1,0,-1,0,1,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node8 : ProofTree := .pairs 3 chunk20 chunk21 chunk22
theorem atNode8 : check pairings triangleTargets node8 prefix8=true :=
  @checked_pairs pairings triangleTargets 3 prefix8 chunk20 chunk21 chunk22 (transport verified20 (by decide +kernel)) (transport verified21 (by decide +kernel)) (transport verified22 (by decide +kernel))

def prefix9 : List V := [![1,1,0,0,0,0,1,0,0,0,0],![1,0,0,0,0,-1,0,1,0,0,0],![1,-1,0,1,0,0,0,0,0,0,0],![1,0,-1,0,1,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node9 : ProofTree := .pairs 2 chunk16 node7 node8
theorem atNode9 : check pairings triangleTargets node9 prefix9=true :=
  @checked_pairs pairings triangleTargets 2 prefix9 chunk16 node7 node8 (transport verified16 (by decide +kernel)) (transport atNode7 (by decide +kernel)) (transport atNode8 (by decide +kernel))

def prefix10 : List V := [![1,0,1,0,0,0,0,0,0,1,0],![1,0,0,0,0,1,0,0,1,0,0],![1,1,0,0,0,0,0,1,0,0,0],![1,0,0,0,0,-1,1,0,0,0,0],![1,-1,0,1,0,0,0,0,0,0,0],![1,0,-1,0,1,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node10 : ProofTree := .pairs 3 chunk25 chunk26 chunk27
theorem atNode10 : check pairings triangleTargets node10 prefix10=true :=
  @checked_pairs pairings triangleTargets 3 prefix10 chunk25 chunk26 chunk27 (transport verified25 (by decide +kernel)) (transport verified26 (by decide +kernel)) (transport verified27 (by decide +kernel))

def prefix11 : List V := [![1,1,0,0,0,0,0,1,0,0,0],![1,0,0,0,0,-1,1,0,0,0,0],![1,-1,0,1,0,0,0,0,0,0,0],![1,0,-1,0,1,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node11 : ProofTree := .pairs 2 chunk23 chunk24 node10
theorem atNode11 : check pairings triangleTargets node11 prefix11=true :=
  @checked_pairs pairings triangleTargets 2 prefix11 chunk23 chunk24 node10 (transport verified23 (by decide +kernel)) (transport verified24 (by decide +kernel)) (transport atNode10 (by decide +kernel))

def prefix12 : List V := [![1,-1,0,1,0,0,0,0,0,0,0],![1,0,-1,0,1,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node12 : ProofTree := .pairs 1 node6 node9 node11
theorem atNode12 : check pairings triangleTargets node12 prefix12=true :=
  @checked_pairs pairings triangleTargets 1 prefix12 node6 node9 node11 (transport atNode6 (by decide +kernel)) (transport atNode9 (by decide +kernel)) (transport atNode11 (by decide +kernel))

def prefix13 : List V := [![1,1,0,0,0,1,0,0,0,0,0],![1,0,0,0,0,0,-1,1,0,0,0],![1,-1,0,0,1,0,0,0,0,0,0],![1,0,-1,1,0,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node13 : ProofTree := .pairs 2 chunk28 chunk29 chunk30
theorem atNode13 : check pairings triangleTargets node13 prefix13=true :=
  @checked_pairs pairings triangleTargets 2 prefix13 chunk28 chunk29 chunk30 (transport verified28 (by decide +kernel)) (transport verified29 (by decide +kernel)) (transport verified30 (by decide +kernel))

def prefix14 : List V := [![1,0,1,0,0,0,0,0,1,0,0],![1,0,0,0,0,1,0,0,0,1,0],![1,1,0,0,0,0,1,0,0,0,0],![1,0,0,0,0,-1,0,1,0,0,0],![1,-1,0,0,1,0,0,0,0,0,0],![1,0,-1,1,0,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node14 : ProofTree := .pairs 3 chunk32 chunk33 chunk34
theorem atNode14 : check pairings triangleTargets node14 prefix14=true :=
  @checked_pairs pairings triangleTargets 3 prefix14 chunk32 chunk33 chunk34 (transport verified32 (by decide +kernel)) (transport verified33 (by decide +kernel)) (transport verified34 (by decide +kernel))

def prefix15 : List V := [![1,1,0,0,0,0,1,0,0,0,0],![1,0,0,0,0,-1,0,1,0,0,0],![1,-1,0,0,1,0,0,0,0,0,0],![1,0,-1,1,0,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node15 : ProofTree := .pairs 2 chunk31 node14 chunk35
theorem atNode15 : check pairings triangleTargets node15 prefix15=true :=
  @checked_pairs pairings triangleTargets 2 prefix15 chunk31 node14 chunk35 (transport verified31 (by decide +kernel)) (transport atNode14 (by decide +kernel)) (transport verified35 (by decide +kernel))

def prefix16 : List V := [![1,0,1,0,0,-1,0,0,0,0,0],![1,0,0,0,0,0,0,0,-1,1,0],![1,1,0,0,0,0,0,1,0,0,0],![1,0,0,0,0,-1,1,0,0,0,0],![1,-1,0,0,1,0,0,0,0,0,0],![1,0,-1,1,0,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node16 : ProofTree := .pairs 3 chunk36 chunk37 chunk38
theorem atNode16 : check pairings triangleTargets node16 prefix16=true :=
  @checked_pairs pairings triangleTargets 3 prefix16 chunk36 chunk37 chunk38 (transport verified36 (by decide +kernel)) (transport verified37 (by decide +kernel)) (transport verified38 (by decide +kernel))

def prefix17 : List V := [![1,0,1,0,0,0,0,0,1,0,0],![1,0,0,0,0,1,0,0,0,1,0],![1,1,0,0,0,0,0,1,0,0,0],![1,0,0,0,0,-1,1,0,0,0,0],![1,-1,0,0,1,0,0,0,0,0,0],![1,0,-1,1,0,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node17 : ProofTree := .pairs 3 chunk39 chunk40 chunk41
theorem atNode17 : check pairings triangleTargets node17 prefix17=true :=
  @checked_pairs pairings triangleTargets 3 prefix17 chunk39 chunk40 chunk41 (transport verified39 (by decide +kernel)) (transport verified40 (by decide +kernel)) (transport verified41 (by decide +kernel))

def prefix18 : List V := [![1,0,1,0,0,0,0,0,0,1,0],![1,0,0,0,0,1,0,0,1,0,0],![1,1,0,0,0,0,0,1,0,0,0],![1,0,0,0,0,-1,1,0,0,0,0],![1,-1,0,0,1,0,0,0,0,0,0],![1,0,-1,1,0,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node18 : ProofTree := .pairs 3 chunk42 chunk43 chunk44
theorem atNode18 : check pairings triangleTargets node18 prefix18=true :=
  @checked_pairs pairings triangleTargets 3 prefix18 chunk42 chunk43 chunk44 (transport verified42 (by decide +kernel)) (transport verified43 (by decide +kernel)) (transport verified44 (by decide +kernel))

def prefix19 : List V := [![1,1,0,0,0,0,0,1,0,0,0],![1,0,0,0,0,-1,1,0,0,0,0],![1,-1,0,0,1,0,0,0,0,0,0],![1,0,-1,1,0,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node19 : ProofTree := .pairs 2 node16 node17 node18
theorem atNode19 : check pairings triangleTargets node19 prefix19=true :=
  @checked_pairs pairings triangleTargets 2 prefix19 node16 node17 node18 (transport atNode16 (by decide +kernel)) (transport atNode17 (by decide +kernel)) (transport atNode18 (by decide +kernel))

def prefix20 : List V := [![1,-1,0,0,1,0,0,0,0,0,0],![1,0,-1,1,0,0,0,0,0,0,0],![2,0,0,0,0,0,0,0,0,0,0]]
def node20 : ProofTree := .pairs 1 node13 node15 node19
theorem atNode20 : check pairings triangleTargets node20 prefix20=true :=
  @checked_pairs pairings triangleTargets 1 prefix20 node13 node15 node19 (transport atNode13 (by decide +kernel)) (transport atNode15 (by decide +kernel)) (transport atNode19 (by decide +kernel))

def prefix21 : List V := [![2,0,0,0,0,0,0,0,0,0,0]]
def node21 : ProofTree := .pairs 0 node4 node12 node20
theorem atNode21 : check pairings triangleTargets node21 prefix21=true :=
  @checked_pairs pairings triangleTargets 0 prefix21 node4 node12 node20 (transport atNode4 (by decide +kernel)) (transport atNode12 (by decide +kernel)) (transport atNode20 (by decide +kernel))

abbrev fullTree := node21
theorem complete_tree : check pairings triangleTargets fullTree [basis 0+basis 0]=true := transport atNode21 (by decide +kernel)
end ETF6
