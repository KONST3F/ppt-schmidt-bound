import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨13/1024,7/512,133/160,1603/1920,15/32,245/512⟩ := coverOfChecked ⟨decode "BDXabXaaDba", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨13/1024,7/512,133/160,1603/1920,245/512,125/256⟩ := coverOfChecked ⟨decode "BDXbBbbXabDXaab", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨13/1024,7/512,133/160,1603/1920,15/32,125/256⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨13/1024,7/512,1603/1920,161/192,15/32,245/512⟩ := coverOfChecked ⟨decode "BDbaDaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨13/1024,7/512,1603/1920,161/192,245/512,125/256⟩ := coverOfChecked ⟨decode "BDXaaaDaa", by decide +kernel⟩
private theorem node5 : LocalCover 1 ⟨13/1024,7/512,1603/1920,161/192,15/32,125/256⟩ := joinCovers .x node3 node4 (by decide +kernel) (by decide +kernel)
theorem frontier131 : LocalCover 1 ⟨13/1024,7/512,133/160,161/192,15/32,125/256⟩ := joinCovers .delta node2 node5 (by decide +kernel) (by decide +kernel)
end PPT.Five
