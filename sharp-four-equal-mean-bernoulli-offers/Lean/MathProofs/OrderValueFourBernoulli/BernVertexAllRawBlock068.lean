import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r1110000101 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 1610612735) (.vertex 3758096383)) (.splitZ (.splitE (.vertex 536870911) (.splitP (.splitQ (.vertex 2147483647) (.vertex 1073741823)) (.splitQ (.vertex 1610612735) (.vertex 536870911)))) (.vertex 2684354559)))
theorem AllVertexPart_r1110000101 : eq4AllCover ⟨⟨140737488355328,175921860444160⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110000101 _ (by decide +kernel)
#print axioms AllVertexPart_r1110000101
private def cert_AllVertexPart_r11100001100 : BernAllVtxCert := (.splitZ (.vertex 1879048191) (.vertex 4026531839))
theorem AllVertexPart_r11100001100 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,175921860444160⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11100001100 _ (by decide +kernel)
#print axioms AllVertexPart_r11100001100
end FourBernoulliIntervals
