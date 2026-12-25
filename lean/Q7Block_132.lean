import Q7Checker

namespace GeneralProfilesD7

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def q7Block_132 : ProfileBlock :=
  { n := 7, p := [1,0,0,6,0], raw := [(2, 8, 0, 21), (3, 12, 0, 56), (4, 16, 0, 126), (5, 20, 0, 252), (6, 24, 0, 462), (7, 28, 0, 792)], recs := [
    { cell := 0, L := 1, typeW := [7], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 854, lowD := 1 },
    { cell := 1, L := 6, typeW := [41], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2576, lowD := 3 },
    { cell := 2, L := 5, typeW := [34], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4298, lowD := 5 },
    { cell := 3, L := 4, typeW := [27], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 861, lowD := 1 },
    { cell := 4, L := 3, typeW := [20], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2590, lowD := 3 },
    { cell := 5, L := 5, typeW := [33], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4326, lowD := 5 },
    { cell := 6, L := 2, typeW := [13], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 868, lowD := 1 },
    { cell := 7, L := 5, typeW := [32], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4354, lowD := 5 },
    { cell := 8, L := 3, typeW := [19], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2618, lowD := 3 },
    { cell := 9, L := 4, typeW := [25], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 875, lowD := 1 },
    { cell := 10, L := 5, typeW := [31], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4382, lowD := 5 },
    { cell := 11, L := 6, typeW := [37], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2632, lowD := 3 },
    { cell := 12, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 1001, lowD := 1 },
    { cell := 13, L := 6, typeW := [41], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2576, lowD := 3 },
    { cell := 14, L := 5, typeW := [34], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4298, lowD := 5 },
    { cell := 15, L := 4, typeW := [27], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 861, lowD := 1 },
    { cell := 16, L := 3, typeW := [20], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2590, lowD := 3 },
    { cell := 17, L := 5, typeW := [33], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4326, lowD := 5 },
    { cell := 18, L := 2, typeW := [13], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 868, lowD := 1 },
    { cell := 19, L := 5, typeW := [32], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4354, lowD := 5 },
    { cell := 20, L := 3, typeW := [19], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2618, lowD := 3 },
    { cell := 21, L := 4, typeW := [25], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 875, lowD := 1 },
    { cell := 22, L := 5, typeW := [31], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 4382, lowD := 5 },
    { cell := 23, L := 6, typeW := [37], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2632, lowD := 3 }
  ] }

theorem q7Block_132_ok : checkBlock q7Block_132 = true := rfl

end GeneralProfilesD7
