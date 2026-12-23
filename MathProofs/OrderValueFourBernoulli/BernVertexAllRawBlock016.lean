import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011000000000 : BernAllVtxCert := (.splitE (.splitP (.splitQ (.vertex 385351679) (.vertex 385351679)) (.splitQ (.vertex 385351679) (.vertex 385348607))) (.splitP (.splitQ (.vertex 385351679) (.vertex 922220543)) (.splitQ (.vertex 1459092479) (.vertex 385349631))))
theorem AllVertexPart_r011000000000 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,175921860444160⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000000000 _ (by decide +kernel)
#print axioms AllVertexPart_r011000000000
private def cert_AllVertexPart_r011000000001 : BernAllVtxCert := (.splitE (.splitP (.vertex 385351679) (.vertex 385350655)) (.vertex 385351679))
theorem AllVertexPart_r011000000001 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,175921860444160⟩,⟨35184372088832,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000000001 _ (by decide +kernel)
#print axioms AllVertexPart_r011000000001
end FourBernoulliIntervals
