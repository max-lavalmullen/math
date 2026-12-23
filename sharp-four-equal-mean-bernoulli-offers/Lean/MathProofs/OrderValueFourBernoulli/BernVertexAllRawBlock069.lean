import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r11100001101 : BernAllVtxCert := (.splitZ (.splitE (.splitP .sym (.splitQ (.vertex 2147483647) .sym)) (.splitP .sym (.splitQ (.vertex 1879048191) .sym))) (.vertex 2952790015))
theorem AllVertexPart_r11100001101 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨140737488355328,175921860444160⟩,⟨175921860444160,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11100001101 _ (by decide +kernel)
#print axioms AllVertexPart_r11100001101
private def cert_AllVertexPart_r11100001110 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.splitQ .sym (.vertex 2147483647)) (.vertex 1610612735)) .sym) (.vertex 3489660927))
theorem AllVertexPart_r11100001110 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,175921860444160⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11100001110 _ (by decide +kernel)
#print axioms AllVertexPart_r11100001110
end FourBernoulliIntervals
