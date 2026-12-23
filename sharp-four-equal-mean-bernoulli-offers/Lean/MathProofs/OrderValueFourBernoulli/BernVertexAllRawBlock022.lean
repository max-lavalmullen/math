import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011000010001011000 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 519569407) (.splitE (.splitP (.vertex 536870911) (.splitQ (.vertex 536607743) (.vertex 528220159))) (.vertex 536870911))) (.splitZ (.vertex 511178751) (.vertex 528480255)))
theorem AllVertexPart_r011000010001011000 : eq4AllCover ⟨⟨0,8796093022208⟩,⟨158329674399744,167125767421952⟩,⟨158329674399744,175921860444160⟩,⟨105553116266496,123145302310912⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000010001011000 _ (by decide +kernel)
#print axioms AllVertexPart_r011000010001011000
private def cert_AllVertexPart_r011000010001011001 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 519306239) (.vertex 536607743)) (.vertex 510915583))
theorem AllVertexPart_r011000010001011001 : eq4AllCover ⟨⟨0,8796093022208⟩,⟨167125767421952,175921860444160⟩,⟨158329674399744,175921860444160⟩,⟨105553116266496,123145302310912⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000010001011001 _ (by decide +kernel)
#print axioms AllVertexPart_r011000010001011001
private def cert_AllVertexPart_r01100001000101101 : BernAllVtxCert := (.splitP (.vertex 536344575) (.splitQ (.vertex 519830527) (.vertex 510915583)))
theorem AllVertexPart_r01100001000101101 : eq4AllCover ⟨⟨8796093022208,17592186044416⟩,⟨158329674399744,175921860444160⟩,⟨158329674399744,175921860444160⟩,⟨105553116266496,123145302310912⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100001000101101 _ (by decide +kernel)
#print axioms AllVertexPart_r01100001000101101
private def cert_AllVertexPart_r0110000100010111 : BernAllVtxCert := (.vertex 528217087)
theorem AllVertexPart_r0110000100010111 : eq4AllCover ⟨⟨0,17592186044416⟩,⟨158329674399744,175921860444160⟩,⟨158329674399744,175921860444160⟩,⟨123145302310912,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110000100010111 _ (by decide +kernel)
#print axioms AllVertexPart_r0110000100010111
private def cert_AllVertexPart_r01100001000110 : BernAllVtxCert := (.vertex 536870911)
theorem AllVertexPart_r01100001000110 : eq4AllCover ⟨⟨17592186044416,35184372088832⟩,⟨140737488355328,158329674399744⟩,⟨140737488355328,175921860444160⟩,⟨105553116266496,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100001000110 _ (by decide +kernel)
#print axioms AllVertexPart_r01100001000110
private def cert_AllVertexPart_r011000010001110 : BernAllVtxCert := (.vertex 536869887)
theorem AllVertexPart_r011000010001110 : eq4AllCover ⟨⟨17592186044416,35184372088832⟩,⟨158329674399744,175921860444160⟩,⟨140737488355328,158329674399744⟩,⟨105553116266496,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000010001110 _ (by decide +kernel)
#print axioms AllVertexPart_r011000010001110
end FourBernoulliIntervals
