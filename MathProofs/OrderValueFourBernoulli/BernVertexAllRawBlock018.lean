import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r01100000011 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.splitQ (.vertex 385348607) (.vertex 376959999)) (.vertex 385086463)) (.vertex 385348607)) (.splitE (.vertex 376697855) (.splitP (.splitQ (.vertex 385348607) (.vertex 376697855)) (.vertex 376697855))))
theorem AllVertexPart_r01100000011 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨175921860444160,211106232532992⟩,⟨175921860444160,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100000011 _ (by decide +kernel)
#print axioms AllVertexPart_r01100000011
private def cert_AllVertexPart_r01100000100 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.vertex 922222591) (.vertex 385351679)) (.splitP (.vertex 1995964415) (.vertex 385351679))) (.splitE (.vertex 385351679) (.splitP (.vertex 922222591) (.vertex 385351679))))
theorem AllVertexPart_r01100000100 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,175921860444160⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100000100 _ (by decide +kernel)
#print axioms AllVertexPart_r01100000100
end FourBernoulliIntervals
